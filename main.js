// ==UserScript==
// @name         GeoFS Realistic Crash Physics
// @namespace    https://geo-fs.com/
// @version      2.16.0
// @description  Impact detection, heavy damage, wreck freezes on impact, charred fuselage, fuselage-wide fire + smoke, Repair Aircraft button.
// @match        https://www.geo-fs.com/geofs.php*
// @match        https://geo-fs.com/geofs.php*
// @match        https://*.geo-fs.com/*
// @run-at       document-idle
// @grant        none
// ==/UserScript==

(function () {
  'use strict';

  /* ------------------------------------------------------------------ *
   *  CONFIG
   * ------------------------------------------------------------------ */
  const CFG = {
    tickMs: 33,
    damageMultiplier: 1.7,      // global "how destructive" knob (1 = mild, 2+ = brutal)
    hardLandingVS: 5.0,         // m/s  hard landing (~1000 fpm)
    severeLandingVS: 8.5,       // m/s  very hard landing (~1700 fpm)
    crashVS: 13.0,              // m/s  destroyed (~2550 fpm) - only "crazy hard" crashes
    wheelsLandingMaxDamage: 0.9,// a hard landing on the wheels alone can never total the aircraft
    crashDecelG: 5.0,           // g of sudden deceleration -> crash
    maxBankAtContact: 25,       // deg
    maxPitchDownAtContact: 12,  // deg
    maxPitchUpAtContact: 16,    // deg
    minSpeedForWingStrike: 40,  // kt
    gearUpScrapeSpeed: 40,      // kt
    charColor: '#1a0d05',       // very dark brown
    charAmount: 0.93,           // 0..1 how strongly the model is recoloured
    sound: true,
    autoResetOnAircraftChange: true,
    // crash physics is switched OFF for anything that is not an aircraft (matched against the
    // vehicle's id / name / type, case-insensitive). Add words here to exclude more.
    excludeRegex: /wing\s*-?suit|skydiv|parachutist|\bhuman\b|\bperson\b|\bpedestrian\b|\bcar\b|\btruck\b|\bbus\b|\bvan\b|\btractor\b|\bmotorc|\bbike\b|\bbicycle\b|\bsegway\b|\btank\b|\btrain\b|\blocomotive\b|\bboat\b|\bship\b|\byacht\b|\bferry\b|\bjet\s*ski\b|\bhovercraft\b|\brover\b|\bgolf\s*cart\b|\bsubmarine\b|\bcarrier\s*vehicle\b/i,
    fireOpacity: 0.913,         // fire + smoke opacity (0..1) - high = you can't see through it
    thickness: 1.6,             // extra fire/smoke density multiplier (raise for even thicker, costs FPS)
    adaptive: true,             // auto-scale fire density to keep your FPS up (and cull when far away)
    quality: 'low',             // 'low' | 'medium' | 'high'  (lower = less lag)
    fireSeconds: 75             // fire stops emitting after this long (0 = burn until repaired)
  };

  // performance presets: stations along the fuselage, emission/burst scale, cockpit emitters, tick rate
  const QUALITY = {
    low:    { scrape: 2, stations: 6,  rate: 0.45, burst: 0.35, cockpit: 3, size: 1.5, tick: 66 },
    medium: { scrape: 3, stations: 10, rate: 0.8,  burst: 0.7,  cockpit: 5, size: 1.2, tick: 50 },
    high:   { scrape: 4, stations: 20, rate: 1.4,  burst: 1,    cockpit: 6, size: 1,   tick: 33 }
  };
  const Q = QUALITY[CFG.quality] || QUALITY.low;

  /* ------------------------------------------------------------------ *
   *  STATE
   * ------------------------------------------------------------------ */
  const S = {
    crashed: false,
    damage: 0,
    engineDamage: 0,
    controlDamage: 0,
    hist: [],
    wasOnGround: false,
    lastAircraft: null,
    lastImpactTime: 0,
    audioCtx: null,
    gearDownValue: null,
    fx: [],
    glowImg: null,
    crashMatrix: null,
    crashGeom: null,
    tinted: [],
    crashTime: 0,
    fxFollow: [],
    followHooked: false,
    followViaRaf: false,
    everCharred: false,
    lastPos: null,
    fireTimer: null,
    scrape: [],
    scrapeGeom: null,
    scrapeOffAt: 0,
    scrapeSnd: null,
    lastScrapeToast: 0,
    events: [],            // crash / repair log, keyed by GeoFS recorder time
    inReplay: false,
    replayCrashed: false,
    lastTapeEnd: null,
    excludeFor: null,
    excludeResult: false,
    excludeLabel: '',
    perfScale: 1
  };

  const KT_TO_MS = 0.514444;
  const FPM_TO_MS = 0.00508;
  const G = 9.80665;

  /* ------------------------------------------------------------------ *
   *  HELPERS
   * ------------------------------------------------------------------ */
  const ready = () =>
    typeof window.geofs !== 'undefined' &&
    geofs.aircraft && geofs.aircraft.instance &&
    geofs.animation && geofs.animation.values;

  const val = () => geofs.animation.values;
  const wrecked = () => S.crashed || S.replayCrashed;

  function pitchDeg() {
    const v = val();
    if (typeof v.atilt === 'number') return v.atilt;
    try { return geofs.aircraft.instance.htr[1] * 180 / Math.PI; } catch (e) { return 0; }
  }
  function rollDeg() {
    const v = val();
    if (typeof v.aroll === 'number') return v.aroll;
    try { return geofs.aircraft.instance.htr[2] * 180 / Math.PI; } catch (e) { return 0; }
  }
  function headingRad() {
    const v = val();
    if (typeof v.heading360 === 'number') return v.heading360 * Math.PI / 180;
    try { return geofs.aircraft.instance.htr[0]; } catch (e) { return 0; }
  }

  // GeoFS gearPosition is 0 = down on most aircraft; learn it from the parked plane.
  function gearRetracted(g) {
    if (g === null || g === undefined) return false;
    const down = S.gearDownValue === null ? 0 : S.gearDownValue;
    return Math.abs(g - down) > 0.5;
  }

  function sample() {
    const v = val();
    return {
      t: performance.now(),
      speedMs: (v.kias || 0) * KT_TO_MS,
      kias: v.kias || 0,
      vsMs: (v.verticalSpeed || 0) * FPM_TO_MS,
      pitch: pitchDeg(),
      roll: rollDeg(),
      gear: typeof v.gearPosition === 'number' ? v.gearPosition : null,
      ground: !!v.groundContact
    };
  }

  function preImpact() {
    const now = performance.now();
    const recent = S.hist.filter(s => now - s.t < 400 && !s.ground);
    const pool = recent.length ? recent : S.hist.slice(-3);
    if (!pool.length) return null;
    return {
      sink: Math.max(...pool.slice(-2).map(s => -s.vsMs), 0),
      speedMs: Math.max(...pool.map(s => s.speedMs)),
      kias: Math.max(...pool.map(s => s.kias)),
      pitch: pool[pool.length - 1].pitch,
      roll: Math.max(...pool.map(s => Math.abs(s.roll))),
      gear: pool[pool.length - 1].gear
    };
  }

  /* ------------------------------------------------------------------ *
   *  UI: toast, Repair Aircraft button
   * ------------------------------------------------------------------ */
  let toastEl, repairBtn, toastTimer;

  function buildUI() {
    toastEl = document.createElement('div');
    Object.assign(toastEl.style, {
      position: 'fixed', top: '14%', left: '50%', transform: 'translateX(-50%)',
      padding: '12px 22px', background: 'rgba(15,15,15,.88)', color: '#fff',
      font: '600 16px system-ui, sans-serif', borderRadius: '8px',
      border: '1px solid #666', zIndex: 99999, display: 'none',
      textAlign: 'center', pointerEvents: 'none', maxWidth: '80vw'
    });

    repairBtn = document.createElement('button');
    repairBtn.textContent = 'Repair Aircraft';
    Object.assign(repairBtn.style, {
      position: 'fixed', left: '10px', bottom: '10px', padding: '5px 11px',
      font: '600 12px system-ui, sans-serif', color: '#fff',
      background: 'rgba(25,25,25,.9)', border: '1px solid #888',
      borderRadius: '6px', cursor: 'pointer', zIndex: 99999, display: 'none'
    });
    repairBtn.addEventListener('click', e => {
      e.stopPropagation();
      resetDamage('Aircraft repaired');
    });

    document.body.appendChild(toastEl);
    document.body.appendChild(repairBtn);
  }

  function toast(msg, color, ms) {
    if (!toastEl) return;
    toastEl.innerHTML = msg;
    toastEl.style.borderColor = color || '#666';
    toastEl.style.display = 'block';
    clearTimeout(toastTimer);
    toastTimer = setTimeout(() => (toastEl.style.display = 'none'), ms || 4000);
  }


  /* ------------------------------------------------------------------ *
   *  SOUND
   * ------------------------------------------------------------------ */
  function audio() {
    const AC = window.AudioContext || window.webkitAudioContext;
    S.audioCtx = S.audioCtx || new AC();
    return S.audioCtx;
  }

  function crashSound(intensity) {
    if (!CFG.sound) return;
    try {
      const ctx = audio();
      const dur = 0.6 + intensity * 1.8;
      const buf = ctx.createBuffer(1, ctx.sampleRate * dur, ctx.sampleRate);
      const d = buf.getChannelData(0);
      for (let i = 0; i < d.length; i++) {
        d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / d.length, 2.5);
      }
      const src = ctx.createBufferSource();
      src.buffer = buf;
      const lp = ctx.createBiquadFilter();
      lp.type = 'lowpass';
      lp.frequency.setValueAtTime(2200, ctx.currentTime);
      lp.frequency.exponentialRampToValueAtTime(120, ctx.currentTime + dur);
      const gain = ctx.createGain();
      gain.gain.value = Math.min(1, 0.35 + intensity * 0.65);
      src.connect(lp); lp.connect(gain); gain.connect(ctx.destination);
      src.start();
    } catch (e) {}
  }

  function boom() {
    if (!CFG.sound) return;
    try {
      const ctx = audio();
      const osc = ctx.createOscillator();
      const gain = ctx.createGain();
      osc.type = 'sine';
      osc.frequency.setValueAtTime(90, ctx.currentTime);
      osc.frequency.exponentialRampToValueAtTime(25, ctx.currentTime + 1.4);
      gain.gain.setValueAtTime(0.9, ctx.currentTime);
      gain.gain.exponentialRampToValueAtTime(0.001, ctx.currentTime + 1.6);
      osc.connect(gain); gain.connect(ctx.destination);
      osc.start(); osc.stop(ctx.currentTime + 1.7);
    } catch (e) {}
  }

  /* ------------------------------------------------------------------ *
   *  CHARRED FUSELAGE  (tints the aircraft model very dark brown; wings stay)
   * ------------------------------------------------------------------ */
  function scanModels(root, maxDepth) {
    const found = [];
    const seen = new WeakSet();
    (function walk(o, depth) {
      if (!o || typeof o !== 'object' || seen.has(o) || depth > maxDepth) return;
      seen.add(o);
      if (typeof Cesium !== 'undefined' && Cesium.Model && o instanceof Cesium.Model) {
        found.push(o);
        return;
      }
      let keys;
      try { keys = Object.keys(o); } catch (e) { return; }
      for (const k of keys) {
        if (/viewer|scene|context|parent|canvas|document|window|_owner/i.test(k)) continue;
        let c;
        try { c = o[k]; } catch (e) { continue; }
        if (c && typeof c === 'object') walk(c, depth + 1);
      }
    })(root, 0);
    return found;
  }

  const charColor = () => Cesium.Color.fromCssColorString(CFG.charColor);
  const isChar = c => { try { return !!c && Cesium.Color.equals(c, charColor()); } catch (e) { return false; } };

  function resetModelColor(m, origColor, origMode, origAmt) {
    try { m.color = origColor && !isChar(origColor) ? origColor : undefined; }
    catch (e) { try { m.color = Cesium.Color.WHITE; } catch (e2) {} }
    try { m.colorBlendMode = origMode !== undefined ? origMode : Cesium.ColorBlendMode.HIGHLIGHT; } catch (e) {}
    try { m.colorBlendAmount = origAmt !== undefined && origAmt !== CFG.charAmount ? origAmt : 0.5; } catch (e) {}
  }

  function charAircraft() {
    if (typeof Cesium === 'undefined' || !Cesium.Model) return;
    try {
      const ac = geofs.aircraft.instance;
      const all = scanModels(ac.object3d || ac, 5);

      // Models that belong to wing parts are left alone (only if they are separate models).
      const wing = new Set();
      const parts = ac.parts || {};
      Object.keys(parts).forEach(n => {
        if (/wing|aileron|flap|slat|spoiler/i.test(n) && parts[n] && parts[n].object3d) {
          scanModels(parts[n].object3d, 4).forEach(m => wing.add(m));
        }
      });
      let targets = all.filter(m => !wing.has(m));
      if (!targets.length) targets = all;

      const col = charColor();
      targets.forEach(m => {
        // never record our own brown as the "original"
        if (!isChar(m.color)) {
          S.tinted.push({ m, color: m.color, mode: m.colorBlendMode, amt: m.colorBlendAmount });
        } else if (!S.tinted.some(t => t.m === m)) {
          S.tinted.push({ m, color: undefined, mode: undefined, amt: undefined });
        }
        m.color = col;
        m.colorBlendMode = Cesium.ColorBlendMode.MIX;
        m.colorBlendAmount = CFG.charAmount;
      });
      S.everCharred = true;
    } catch (e) { console.warn('[Crash Physics] charring failed', e); }
  }

  function uncharAircraft() {
    if (typeof Cesium === 'undefined') { S.tinted = []; return; }
    // 1) models we recorded
    S.tinted.forEach(t => resetModelColor(t.m, t.color, t.mode, t.amt));
    S.tinted = [];
    // 2) safety net: anything on the current aircraft still wearing our brown
    try {
      const ac = geofs.aircraft.instance;
      scanModels(ac.object3d || ac, 5).forEach(m => {
        if (isChar(m.color)) resetModelColor(m, undefined, undefined, undefined);
      });
    } catch (e) {}
  }

  /* ------------------------------------------------------------------ *
   *  EXPLOSION + FUSELAGE FIRE  (Cesium particle systems)
   * ------------------------------------------------------------------ */
  function glowTexture() {
    if (S.glowImg) return S.glowImg;
    const c = document.createElement('canvas');
    c.width = c.height = 64;
    const g = c.getContext('2d');
    const gr = g.createRadialGradient(32, 32, 0, 32, 32, 32);
    gr.addColorStop(0, 'rgba(255,255,255,1)');
    gr.addColorStop(0.8, 'rgba(255,255,255,1)');
    gr.addColorStop(1, 'rgba(255,255,255,0)');
    g.fillStyle = gr;
    g.fillRect(0, 0, 64, 64);
    S.glowImg = c.toDataURL();
    return S.glowImg;
  }

  function getScene() {
    const viewer = (geofs.api && geofs.api.viewer) || window.viewer;
    return viewer ? viewer.scene : null;
  }

  function fxMatrix() {
    const lla = geofs.aircraft.instance.llaLocation;   // [lat, lon, alt m]
    const pos = Cesium.Cartesian3.fromDegrees(lla[1], lla[0], lla[2]);
    return Cesium.Transforms.eastNorthUpToFixedFrame(pos);
  }

  function crashGeometry() {
    const ac = geofs.aircraft.instance;
    let L = 25, cockpit = null;

    // 1) length estimate from collision points
    try {
      const cp = ac.definition.collisionPoints;
      if (cp && cp.length) {
        const ys = cp.map(p => p[1]);
        const span = Math.max(...ys) - Math.min(...ys);
        if (span > 2) L = Math.max(L * 0.6, span * 1.5);
      }
    } catch (e) {}

    // 2) length estimate from the 3D model's bounding sphere (covers whole airframe)
    let boundR = 0;
    try {
      const models = scanModels(ac.object3d || ac, 5);
      models.forEach(m => {
        const r = m.boundingSphere && m.boundingSphere.radius;
        if (r && isFinite(r)) { L = Math.max(L, r * 1.8); boundR = Math.max(boundR, r); }
      });
    } catch (e) {}

    // 2b) wings: half-span, position along the fuselage and height, from the wing/aileron/flap parts
    let wingHalf = 0, wingY = 0, wingZ = 0;
    try {
      const parts = ac.definition.parts;
      if (Array.isArray(parts)) {
        const xs = [], ys = [], zs = [];
        parts.forEach(pt => {
          if (pt && /wing|aileron|flap|slat|spoiler/i.test(pt.name || '') && Array.isArray(pt.position)) {
            xs.push(Math.abs(pt.position[0])); ys.push(pt.position[1]); zs.push(pt.position[2]);
          }
        });
        const avg = a => a.reduce((x, y) => x + y, 0) / a.length;
        if (xs.length && Math.max(...xs) > 1.5) {
          wingHalf = Math.max(...xs) * 1.2;
          wingY = avg(ys); wingZ = avg(zs);
        }
      }
    } catch (e) {}
    if (!wingHalf) wingHalf = boundR ? boundR * 0.9 : L * 0.45;   // fallback: from model size

    // 3) cockpit camera position (aircraft-local: x right, y forward, z up)
    try {
      const cams = ac.definition.cameras;
      let c = null;
      if (Array.isArray(cams)) c = cams.find(x => x && /cockpit/i.test(x.name || '')) || null;
      else if (cams) c = cams.cockpit || null;
      if (c && c.position && c.position.length >= 3) cockpit = [c.position[0], c.position[1], c.position[2]];
    } catch (e) {}

    L = Math.max(12, Math.min(80, L));
    let noseY = L / 2;
    if (cockpit) noseY = Math.max(noseY, cockpit[1] + 2.5);
    const tailY = Math.min(-L / 2, noseY - L);
    wingHalf = Math.max(3, Math.min(45, wingHalf));
    wingY = Math.max(tailY, Math.min(noseY, wingY));
    return { L, h: headingRad(), noseY, tailY, cockpit, wingHalf, wingY, wingZ };
  }

  // Matrix that maps aircraft-local coords (x right, y forward, z up) to world,
  // using the aircraft's CURRENT position, heading, pitch and roll.
  function poseMatrix() {
    const h = headingRad();
    // heading only: flames should always rise straight up, not tilt with a rolled/pitched wreck
    const p = 0, r = 0;
    const cp = Math.cos(p), sp = Math.sin(p), cr = Math.cos(r), sr = Math.sin(r);
    const ch = Math.cos(h), sh = Math.sin(h);

    // start with local axes in ENU, then roll (about forward), pitch (about right), heading (about up)
    let right = [1, 0, 0], fwd = [0, 1, 0], up = [0, 0, 1];
    const comb = (a, ka, b, kb) => [a[0] * ka + b[0] * kb, a[1] * ka + b[1] * kb, a[2] * ka + b[2] * kb];
    // roll: positive = right wing down
    let r2 = comb(right, cr, up, -sr), u2 = comb(up, cr, right, sr);
    right = r2; up = u2;
    // pitch: positive = nose up
    let f3 = comb(fwd, cp, up, sp), u3 = comb(up, cp, fwd, -sp);
    fwd = f3; up = u3;
    // heading: clockwise from north (east, north) -> rotate
    const rotZ = v => [v[0] * ch + v[1] * sh, -v[0] * sh + v[1] * ch, v[2]];
    right = rotZ(right); fwd = rotZ(fwd); up = rotZ(up);

    const rot = Cesium.Matrix3.fromArray([
      right[0], right[1], right[2],
      fwd[0], fwd[1], fwd[2],
      up[0], up[1], up[2]
    ]);
    const local = Cesium.Matrix4.fromRotationTranslation(rot, Cesium.Cartesian3.ZERO);
    return Cesium.Matrix4.multiply(fxMatrix(), local, new Cesium.Matrix4());
  }

  // Cesium culls a particle system when its (inaccurate) bounding volume leaves the view, which
  // made the fire blink in and out as the camera turned. Switch that culling off for our systems.
  function disableCulling() {
    S.fx.forEach(ps => {
      try {
        const bc = ps._billboardCollection;
        if (bc && bc._colorCommands) bc._colorCommands.forEach(c => { c.cull = false; });
      } catch (e) {}
    });
  }

  // Keep fire/smoke emitters glued to the aircraft as it moves
  function updateFollow() {
    disableCulling();
    if (!S.fxFollow.length || !ready()) return;
    try {
      const m = poseMatrix();
      S.fxFollow.forEach(ps => { ps.modelMatrix = m; });
    } catch (e) {}
  }

  function hookFollow() {
    if (S.followHooked) return;
    try {
      const scene = getScene();
      if (scene && scene.preUpdate) {
        scene.preUpdate.addEventListener(updateFollow);   // runs just before each frame is drawn
        S.followHooked = true;
        return;
      }
    } catch (e) {}
    S.followViaRaf = true;
    S.followHooked = true;
  }

  // Emits from a random point inside a w x l x h box, moving straight up (+z).
  // `lat` = sideways jitter (0 = perfectly vertical). Cesium accepts any object with emit().
  function upEmitter(w, l, h, lat) {
    const V = Cesium.Cartesian3;
    return {
      emit(particle) {
        particle.position = new V((Math.random() - 0.5) * w, (Math.random() - 0.5) * l, (Math.random() - 0.5) * h);
        particle.velocity = new V((Math.random() - 0.5) * lat, (Math.random() - 0.5) * lat, 1);
      }
    };
  }

  function addSystem(opts) {
    const scene = getScene();
    if (!scene) return null;
    const hasMeters = Cesium.ParticleSystem.prototype.hasOwnProperty('sizeInMeters');
    const K = hasMeters ? 1 : 6;
    const sz = m => new Cesium.Cartesian2(m * K, m * K);
    opts.image = glowTexture();
    const follow = !!opts.follow;
    delete opts.follow;
    opts.modelMatrix = opts.modelMatrix || (follow ? poseMatrix() : (S.crashMatrix || fxMatrix()));
    opts.minimumImageSize = sz(opts.minSize);
    opts.maximumImageSize = sz(opts.maxSize);
    delete opts.minSize; delete opts.maxSize;
    if (hasMeters) opts.sizeInMeters = true;
    const base = opts.emissionRate || 0;
    const ps = new Cesium.ParticleSystem(opts);
    ps.__base = base;
    scene.primitives.add(ps);
    S.fx.push(ps);
    if (follow) S.fxFollow.push(ps);
    return ps;
  }

  function explode() {
    boom();
    if (typeof Cesium === 'undefined') return;
    try {
      S.crashMatrix = fxMatrix();
      S.crashGeom = crashGeometry();
      const C = Cesium.Color, OP = CFG.fireOpacity;
      const R = Math.max(3, S.crashGeom.L / 4);
      const burst = n => { const k = Math.max(8, Math.round(n * Q.burst)); return [new Cesium.ParticleBurst({ time: 0, minimum: k, maximum: k + 10 })]; };

      addSystem({   // fireball
        emitter: new Cesium.SphereEmitter(R), emissionRate: 0, bursts: burst(140),
        loop: false, lifetime: 1,
        startColor: new C(1, 0.9, 0.5, OP), endColor: new C(1, 0.3, 0.02, OP * 0.5),
        startScale: 1, endScale: 4,
        minimumParticleLife: 0.8, maximumParticleLife: 2.0,
        minimumSpeed: 8, maximumSpeed: 30, minSize: 14, maxSize: 26
      });
      addSystem({   // sparks / debris glow
        emitter: new Cesium.SphereEmitter(R * 0.6), emissionRate: 0, bursts: burst(90),
        loop: false, lifetime: 1,
        startColor: new C(1, 0.8, 0.3, 1), endColor: new C(1, 0.2, 0, 0),
        startScale: 1, endScale: 0.3,
        minimumParticleLife: 1, maximumParticleLife: 2.6,
        minimumSpeed: 20, maximumSpeed: 60, minSize: 0.8, maxSize: 2
      });
      addSystem({   // black smoke puff
        emitter: upEmitter(R * 1.6, R * 1.6, R, 0.5), emissionRate: 0, bursts: burst(60),
        loop: false, lifetime: 1,
        startColor: new C(0.06, 0.05, 0.05, OP), endColor: new C(0.18, 0.17, 0.16, OP * 0.65),
        startScale: 1, endScale: 5,
        minimumParticleLife: 3, maximumParticleLife: 6,
        minimumSpeed: 5, maximumSpeed: 16, minSize: 18, maxSize: 30
      });
      // one-shot blast systems are finished after a few seconds; remove them
      const blast = S.fx.slice();
      setTimeout(() => removeSystems(blast), 9000);
    } catch (e) { console.warn('[Crash Physics] explosion failed', e); }

    setTimeout(() => { if (wrecked()) startFire(); }, 300);
  }

  // Per-particle turbulence: wobbling lateral forces (flicker / eddies), upward buoyancy, light damping.
  // Particle velocity is in world space, so "up" is just the normalised position vector.
  function turbulence(amount, rise, damp) {
    return function (p, dt) {
      if (p.__s === undefined) p.__s = Math.random() * 6.283;
      const t = p.age * 2.4 + p.__s;
      const v = p.velocity, pos = p.position;
      v.x += (Math.sin(t * 1.3) + 0.5 * Math.sin(t * 2.7 + 1.7)) * amount * dt;
      v.y += (Math.sin(t * 1.1 + 2.1) + 0.5 * Math.sin(t * 3.1 + 0.4)) * amount * dt;
      v.z += (Math.sin(t * 1.7 + 4.2) + 0.5 * Math.sin(t * 2.3 + 3.3)) * amount * dt;
      if (rise) {
        const l = Math.sqrt(pos.x * pos.x + pos.y * pos.y + pos.z * pos.z) || 1;
        v.x += pos.x / l * rise * dt; v.y += pos.y / l * rise * dt; v.z += pos.z / l * rise * dt;
      }
      if (damp) { const k = Math.max(0, 1 - damp * dt); v.x *= k; v.y *= k; v.z *= k; }
    };
  }

  // Fire from nose to tail + around the cockpit.
  // Compressed: one wide emitter per layer spans the WHOLE fuselage (4 particle systems instead
  // of ~18). Particles rise (never sideways), with turbulence so it billows and flickers.
  function startFire() {
    if (typeof Cesium === 'undefined') return;
    try {
      const C = Cesium.Color, V = Cesium.Cartesian3;
      const g = S.crashGeom || crashGeometry();
      const total = g.noseY - g.tailY;
      const cy = (g.noseY + g.tailY) / 2;
      const at = (x, y, z) => Cesium.Matrix4.fromTranslation(new V(x, y, z));
      const box = (w, l, h, lat) => upEmitter(w, l, h, lat === undefined ? 0.3 : lat);

      S.perfScale = 1;
      const sc = Q.size, rt = Q.rate * CFG.thickness, OP = CFG.fireOpacity;

      // flames: taper as they rise, strong flicker
      const flame = (emitter, m, rate, minS, maxS) => addSystem({
        follow: true, emitter, emitterModelMatrix: m, emissionRate: rate * rt,
        startColor: new C(1, 0.6, 0.1, OP), endColor: new C(0.85, 0.12, 0, OP * 0.7),
        startScale: 1.1, endScale: 0.45,
        minimumParticleLife: 0.7, maximumParticleLife: 1.5,
        minimumSpeed: 4, maximumSpeed: 9, minSize: minS * sc, maxSize: maxS * sc,
        updateCallback: turbulence(7, 4, 0.6)
      });
      // hot yellow-white core
      const core = (emitter, m, rate) => addSystem({
        follow: true, emitter, emitterModelMatrix: m, emissionRate: rate * rt,
        startColor: new C(1, 0.95, 0.65, OP), endColor: new C(1, 0.5, 0.03, OP * 0.7),
        startScale: 1, endScale: 0.5,
        minimumParticleLife: 0.45, maximumParticleLife: 1.0,
        minimumSpeed: 3, maximumSpeed: 7, minSize: 3.5 * sc, maxSize: 6.5 * sc,
        updateCallback: turbulence(6, 3, 0.7)
      });
      // smoke: starts fire-lit dark brown, ends charcoal grey; narrow column, accelerates upward
      const smoke = (emitter, m, rate) => addSystem({
        follow: true, emitter, emitterModelMatrix: m, emissionRate: rate * rt,
        startColor: new C(0.14, 0.08, 0.045, OP), endColor: new C(0.17, 0.165, 0.16, OP * 0.85),
        startScale: 1, endScale: 2.2,
        minimumParticleLife: 6, maximumParticleLife: 11,
        minimumSpeed: 4, maximumSpeed: 8, minSize: 4 * sc, maxSize: 8 * sc,
        updateCallback: turbulence(1.8, 1.2, 0.18)
      });

      // whole fuselage, tail to nose
      flame(box(2.8, total, 1.2, 0.35), at(0, cy, 0.9), 130, 5, 9);
      core(box(1.8, total * 0.85, 1.0, 0.25), at(0, cy, 1.1), 50);
      smoke(box(1.8, total * 0.55, 1.0, 0.04), at(0, cy, 2.5), 26);

      // fire across both wings (swept back on larger aircraft)
      {
        const half = g.wingHalf;
        const chord = Math.max(2.5, Math.min(8, half * 0.38));
        const sweep = total > 22 ? 0.22 : 0;
        const wz = Math.max(-1.5, Math.min(3, g.wingZ)) + 0.5;
        const wr = Math.min(110, 25 + half * 2.6);
        [-1, 1].forEach(side => {
          flame(box(half * 0.95, chord, 0.8, 0.35),
                at(side * half * 0.5, g.wingY - sweep * half * 0.5, wz), wr * 0.55, 5, 9);
        });
        core(box(half * 1.8, chord * 0.7, 0.6, 0.25),
             at(0, g.wingY - sweep * half * 0.35, wz + 0.1), wr * 0.45);
      }

      // extra-dense flames around the cockpit so you can see them from inside
      if (g.cockpit) {
        const z = Math.max(0.5, Math.min(5, g.cockpit[2]));
        flame(box(2.8, 3.6, 1.2, 0.3), at(g.cockpit[0], g.cockpit[1], z - 0.2), 70, 6, 11);
      } else {
        flame(box(2.8, total * 0.34, 1.2, 0.3), at(0, g.noseY - total * 0.17, 1.4), 70, 6, 11);
      }
      hookFollow();

      // stop emitting after fireSeconds so a long session doesn't keep the GPU busy
      if (CFG.fireSeconds > 0) {
        clearTimeout(S.fireTimer);
        S.fireTimer = setTimeout(() => {
          S.fxFollow.forEach(ps => { try { ps.emissionRate = 0; ps.__base = 0; } catch (e) {} });
          setTimeout(() => { if (wrecked()) { removeSystems(S.fx.slice()); S.fxFollow = []; } }, 12000);
        }, CFG.fireSeconds * 1000);
      }
    } catch (e) { console.warn('[Crash Physics] fire failed', e); }
  }

  /* adaptive density: back off when FPS drops, and thin out / hide when the wreck is far away */
  function applyFxScale() {
    if (!S.fxFollow.length) return;
    let near = 1;
    try {
      const cam = getScene().camera.positionWC;
      const c = Cesium.Matrix4.getTranslation(poseMatrix(), new Cesium.Cartesian3());
      const d = Cesium.Cartesian3.distance(cam, c);
      near = d < 1500 ? 1 : d > 6000 ? 0 : 1 - (d - 1500) / 4500;
    } catch (e) {}
    const k = S.perfScale * near;
    S.fxFollow.forEach(ps => {
      if (ps.__kind || ps.__base === undefined) return;      // scrape effects manage themselves
      try { ps.emissionRate = ps.__base * k; ps.show = k > 0.03; } catch (e) {}
    });
  }

  let pwLast = 0, pwEma = 16.7, pwBest = 1e9, pwCheck = 0;
  function perfWatch() {
    if (!CFG.adaptive || !S.fxFollow.length) { pwLast = 0; return; }
    const now = performance.now();
    if (pwLast) {
      const dt = now - pwLast;
      if (dt < 250) { pwEma = pwEma * 0.95 + dt * 0.05; pwBest = Math.min(pwBest, pwEma); }
    }
    pwLast = now;
    if (now - pwCheck > 1000) {
      pwCheck = now;
      if (pwEma > Math.max(30, pwBest * 2)) S.perfScale = Math.max(0.4, S.perfScale * 0.9);
      else if (pwEma < 24) S.perfScale = Math.min(1, S.perfScale * 1.05 + 0.01);
      applyFxScale();
    }
  }

  function removeSystems(list) {
    const scene = getScene();
    list.forEach(ps => {
      try { scene && scene.primitives.remove(ps); } catch (e) {}
      const i = S.fx.indexOf(ps); if (i >= 0) S.fx.splice(i, 1);
      const j = S.fxFollow.indexOf(ps); if (j >= 0) S.fxFollow.splice(j, 1);
      const k = S.scrape.indexOf(ps); if (k >= 0) S.scrape.splice(k, 1);
    });
  }

  /* ------------------------------------------------------------------ *
   *  BELLY SCRAPE: sparks, grit smoke and grinding metal sound
   *  (gear up + on the ground + moving)
   * ------------------------------------------------------------------ */
  function startScrape() {
    if (S.scrape.length || typeof Cesium === 'undefined') return;
    try {
      const C = Cesium.Color;
      const g = S.scrapeGeom || (S.scrapeGeom = crashGeometry());
      const total = g.noseY - g.tailY;
      // ground level under the aircraft origin (belly is touching it)
      const agl = (val().haglFeet || 0) * 0.3048;
      const z = -Math.min(4, agl > 0.2 ? agl : 1.2);
      const n = Q.scrape;
      for (let i = 0; i < n; i++) {
        const y = g.tailY + (0.3 + 0.4 * (n === 1 ? 0.5 : i / (n - 1))) * total;
        const ps = addSystem({     // sparks
          follow: true,
          emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(55)),
          emitterModelMatrix: Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3((i % 2 ? 0.7 : -0.7), y, z)),
          emissionRate: 0,
          startColor: new C(1, 0.9, 0.5, 1), endColor: new C(1, 0.3, 0, 0),
          startScale: 1, endScale: 0.4,
          minimumParticleLife: 0.25, maximumParticleLife: 0.7,
          minimumSpeed: 4, maximumSpeed: 14, minSize: 0.3, maxSize: 0.7
        });
        if (ps) { ps.__kind = 'spark'; S.scrape.push(ps); }
      }
      const dust = addSystem({     // grit / dust cloud
        follow: true,
        emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(40)),
        emitterModelMatrix: Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3(0, g.tailY + 0.5 * total, z)),
        emissionRate: 0,
        startColor: new C(0.55, 0.5, 0.45, 0.5), endColor: new C(0.6, 0.6, 0.6, 0),
        startScale: 1, endScale: 3,
        minimumParticleLife: 1, maximumParticleLife: 2.2,
        minimumSpeed: 2, maximumSpeed: 6, minSize: 2.5, maxSize: 5
      });
      if (dust) { dust.__kind = 'dust'; S.scrape.push(dust); }
      hookFollow();
    } catch (e) { console.warn('[Crash Physics] scrape effect failed', e); }
  }

  function scrapeSound(f) {
    if (!CFG.sound) return;
    try {
      let snd = S.scrapeSnd;
      if (!snd) {
        if (f <= 0) return;
        const ctx = audio();
        if (ctx.state === 'suspended') ctx.resume();
        const buf = ctx.createBuffer(1, ctx.sampleRate * 2, ctx.sampleRate);
        const d = buf.getChannelData(0);
        for (let i = 0; i < d.length; i++) d[i] = Math.random() * 2 - 1;
        const src = ctx.createBufferSource();
        src.buffer = buf; src.loop = true;
        const bp = ctx.createBiquadFilter();
        bp.type = 'bandpass'; bp.frequency.value = 1700; bp.Q.value = 1.1;
        const lfo = ctx.createOscillator();      // wobble = metallic screech
        const lfoGain = ctx.createGain();
        lfo.frequency.value = 6.5; lfoGain.gain.value = 450;
        lfo.connect(lfoGain); lfoGain.connect(bp.frequency);
        const gain = ctx.createGain();
        gain.gain.value = 0;
        src.connect(bp); bp.connect(gain); gain.connect(ctx.destination);
        src.start(); lfo.start();
        snd = S.scrapeSnd = { ctx, src, lfo, gain };
      }
      snd.gain.gain.setTargetAtTime(f > 0 ? 0.04 + 0.22 * f : 0, snd.ctx.currentTime, 0.12);
    } catch (e) {}
  }

  function stopScrape() {
    removeSystems(S.scrape.slice());
    S.scrape = [];
    S.scrapeOffAt = 0;
    S.scrapeGeom = null;
    scrapeSound(0);
  }

  function updateScrape(cur) {
    const now = performance.now();
    const on = !wrecked() && cur.ground && gearRetracted(cur.gear) && cur.kias > 8;

    if (on) {
      const f = Math.min(1, Math.max(0.15, (cur.kias - 8) / 80));
      if (!S.scrape.length) {
        startScrape();
        if (now - S.lastScrapeToast > 10000) {
          S.lastScrapeToast = now;
          toast('<span style="color:#ffcc66">Belly landing &mdash; metal scraping</span>', '#e80', 3000);
        }
      }
      S.scrapeOffAt = 0;
      S.scrape.forEach(ps => {
        try { ps.emissionRate = (ps.__kind === 'dust' ? 16 : 150) * f * Q.rate; } catch (e) {}
      });
      scrapeSound(f);
      // grinding wears the engines/props slowly
      if (!S.inReplay) S.engineDamage = Math.min(0.6, S.engineDamage + 0.0006 * f * Q.tick / 33);
    } else {
      if (S.scrape.length) {
        S.scrape.forEach(ps => { try { ps.emissionRate = 0; } catch (e) {} });
        if (!S.scrapeOffAt) S.scrapeOffAt = now;
        else if (now - S.scrapeOffAt > 4000) stopScrape();
      }
      if (S.scrapeSnd) scrapeSound(0);
    }
  }

  function clearFire() {
    S.perfScale = 1;
    clearTimeout(S.fireTimer);
    const scene = getScene();
    S.fx.forEach(ps => { try { scene && scene.primitives.remove(ps); } catch (e) {} });
    S.fx = [];
    S.fxFollow = [];
    S.scrape = [];
    S.crashMatrix = null;
    S.crashGeom = null;
  }

  /* ------------------------------------------------------------------ *
   *  DAMAGE
   * ------------------------------------------------------------------ */
  function killEngines() {
    const ac = geofs.aircraft.instance;
    try { if (typeof ac.stopEngine === 'function') ac.stopEngine(); } catch (e) {}
    try { if (ac.engine) ac.engine.on = false; } catch (e) {}
    try { if (ac.engines) ac.engines.forEach(en => { en.on = false; }); } catch (e) {}
  }

  function applyImpact(info) {
    // a hard landing on the wheels is survivable: no extra multiplier, capped damage, no crash
    const wheels = !!info.wheelsOnly && !info.destroyed;
    const severity = info.severity * (wheels ? 1 : CFG.damageMultiplier);
    const { reasons } = info;
    S.lastImpactTime = performance.now();
    S.damage = wheels
      ? Math.max(S.damage, Math.min(CFG.wheelsLandingMaxDamage, S.damage + severity))
      : Math.min(1, S.damage + severity);

    crashSound(Math.min(1, severity));

    if (info.destroyed || S.damage >= 1) {
      S.crashed = true;
      logEvent('crash');
      stopScrape();
      beginFreeze();              // stop dead on impact
      killEngines();
      charAircraft();             // wings kept, fuselage charred
      explode();
      repairBtn.style.display = 'block';
      toast('<span style="color:#ff6666">&#9888; AIRCRAFT DESTROYED</span><br>' +
            '<span style="font-weight:400;font-size:13px">' + reasons.join(' &bull; ') + '</span>',
            '#c00', 6000);
      return;
    }

    if (wheels) {
      // bent-gear / bruised-airframe territory: barely touches engines and controls
      S.engineDamage = Math.min(1, S.engineDamage + severity * 0.05);
      S.controlDamage = Math.min(1, S.controlDamage + severity * 0.05);
      toast('<span style="color:#ffe066">' + (severity > 0.5 ? 'Very hard landing' : 'Hard landing') + '</span><br>' +
            '<span style="font-weight:400;font-size:13px">' + reasons.join(' &bull; ') + '</span>',
            severity > 0.5 ? '#e80' : '#cc0', 4000);
    } else if (severity > 0.5) {
      S.engineDamage = Math.min(1, S.engineDamage + severity * 0.9);
      S.controlDamage = Math.min(1, S.controlDamage + severity * 0.6);
      toast('<span style="color:#ffaa33">SEVERE DAMAGE</span><br>' +
            '<span style="font-weight:400;font-size:13px">' + reasons.join(' &bull; ') + '</span>',
            '#e80', 5500);
    } else {
      S.engineDamage = Math.min(1, S.engineDamage + severity * 0.4);
      S.controlDamage = Math.min(1, S.controlDamage + severity * 0.25);
      toast('<span style="color:#ffe066">Hard landing</span><br>' +
            '<span style="font-weight:400;font-size:13px">' + reasons.join(' &bull; ') + '</span>',
            '#cc0', 4000);
    }
  }

  function evaluateTouchdown() {
    const pre = preImpact();
    if (!pre) return;
    const reasons = [];
    let severity = 0, destroyed = false, other = false;

    if (pre.sink >= CFG.crashVS) {
      severity += 1.2; destroyed = true;
      reasons.push('Sink rate ' + Math.round(pre.sink / FPM_TO_MS) + ' fpm');
    } else if (pre.sink >= CFG.severeLandingVS) {
      severity += 0.6 + (pre.sink - CFG.severeLandingVS) / (CFG.crashVS - CFG.severeLandingVS) * 0.4;
      reasons.push('Sink rate ' + Math.round(pre.sink / FPM_TO_MS) + ' fpm');
    } else if (pre.sink >= CFG.hardLandingVS) {
      severity += 0.2 + (pre.sink - CFG.hardLandingVS) / (CFG.severeLandingVS - CFG.hardLandingVS) * 0.35;
      reasons.push('Sink rate ' + Math.round(pre.sink / FPM_TO_MS) + ' fpm');
    }

    if (pre.roll > CFG.maxBankAtContact && pre.kias > CFG.minSpeedForWingStrike) {
      severity += Math.min(1.3, (pre.roll - CFG.maxBankAtContact) / 20 + 0.5);
      other = true;
      reasons.push('Wing strike (' + Math.round(pre.roll) + '° bank)');
      if (pre.roll > 45 && pre.kias > 60) destroyed = true;
    }

    if (pre.pitch < -CFG.maxPitchDownAtContact && pre.kias > 45) {
      severity += Math.min(1.3, (-pre.pitch - CFG.maxPitchDownAtContact) / 15 + 0.6);
      other = true;
      reasons.push('Nose-first impact');
      if (-pre.pitch > 25 && pre.kias > 70) destroyed = true;
    }

    if (pre.pitch > CFG.maxPitchUpAtContact && pre.kias > 50) {
      severity += 0.35;
      other = true;
      reasons.push('Tail strike');
    }

    if (gearRetracted(pre.gear) && pre.kias > CFG.gearUpScrapeSpeed) {
      severity += 0.1 + Math.min(0.15, pre.kias / 1000);
      other = true;
      reasons.push('Belly landing');
    }

    if (pre.kias > 220 && pre.sink > 2) {
      severity += 0.9; destroyed = true;
      other = true;
      reasons.push('High-speed impact');
    }

    const wheelsOnly = !other && !destroyed && !gearRetracted(pre.gear);
    if (severity > 0.1) applyImpact({ severity, reasons, destroyed, wheelsOnly });
  }

  function evaluateDecel() {
    if (S.crashed || S.hist.length < 4) return;
    const a = S.hist[S.hist.length - 1];
    const b = S.hist[S.hist.length - 4];
    const dt = (a.t - b.t) / 1000;
    if (dt <= 0.03 || dt > 0.5) return;
    const decel = (b.speedMs - a.speedMs) / dt / G;
    if (decel > CFG.crashDecelG && b.kias > 50 &&
        performance.now() - S.lastImpactTime > 1500) {
      applyImpact({
        severity: Math.min(1.6, decel / 8),
        reasons: ['Sudden deceleration (' + decel.toFixed(1) + ' g)'],
        destroyed: decel > 9
      });
    }
  }

  /* ------------------------------------------------------------------ *
   *  WRECK STOP: smooth, time-based braking (no snapping, no pinning)
   *
   *  Instead of overwriting the aircraft's pose (which fights the physics
   *  engine and causes jitter), we bleed off its linear and angular velocity
   *  with an exponential decay applied once per frame. It slides to a halt in
   *  well under a second and any bounce is absorbed.
   * ------------------------------------------------------------------ */
  let lastFreezeT = 0;

  function beginFreeze() {
    S.crashTime = performance.now();
    lastFreezeT = S.crashTime;
  }

  function freezeStep() {
    if (!S.crashed || S.inReplay || !ready()) return;
    const now = performance.now();
    const dt = Math.min(0.1, Math.max(0.001, (now - lastFreezeT) / 1000));
    lastFreezeT = now;

    // gentle at first (no violent jerk), then firmer so it settles fully
    const age = (now - S.crashTime) / 1000;
    const kLin = age < 0.5 ? 7 : 16;     // 1/s decay rates
    const kAng = age < 0.5 ? 10 : 24;
    const fLin = Math.exp(-kLin * dt);
    const fAng = Math.exp(-kAng * dt);

    try {
      const rb = geofs.aircraft.instance.rigidBody;
      if (rb) {
        // GeoFS names these v_linearVelocity / v_angularVelocity (there is no rb.v / rb.w),
        // and exposes get/set methods; use those, falling back to the raw arrays.
        const decay = (getName, setName, arrName, f, eps) => {
          let v = null;
          if (typeof rb[getName] === 'function') v = rb[getName]();
          else if (rb[arrName]) v = rb[arrName];
          if (!v) return;
          const out = [0, 0, 0];
          for (let i = 0; i < 3; i++) {
            out[i] = v[i] * f;
            if (Math.abs(out[i]) < eps) out[i] = 0;   // kill micro-drift at rest
          }
          if (typeof rb[setName] === 'function') rb[setName](out);
          else if (rb[arrName]) { rb[arrName][0] = out[0]; rb[arrName][1] = out[1]; rb[arrName][2] = out[2]; }
        };
        decay('getLinearVelocity', 'setLinearVelocity', 'v_linearVelocity', fLin, 0.02);
        decay('getAngularVelocity', 'setAngularVelocity', 'v_angularVelocity', fAng, 0.01);
      }
    } catch (e) {}

    try {
      geofs.controls.throttle = 0;
      geofs.controls.rawPitch = 0;
      geofs.controls.pitch = 0;
      geofs.controls.roll = 0;
      geofs.controls.yaw = 0;
      geofs.controls.brakes = 1;
    } catch (e) {}
  }

  function freezeLoop() {
    freezeStep();
    if (S.followViaRaf) updateFollow();
    perfWatch();
    requestAnimationFrame(freezeLoop);
  }

  /* ------------------------------------------------------------------ *
   *  CONTINUOUS EFFECTS
   * ------------------------------------------------------------------ */
  function continuousEffects() {
    const v = val();

    if (S.crashed) {
      killEngines();
      return;
    }

    if (S.engineDamage > 0.05) {
      try {
        const cap = 1 - S.engineDamage * 0.85;
        if (geofs.controls.throttle > cap) geofs.controls.throttle = cap;
        if (S.engineDamage > 0.9) killEngines();
      } catch (e) {}
    }

    if (S.controlDamage > 0.05) {
      try {
        const auth = 1 - S.controlDamage * 0.7;
        geofs.controls.pitch *= auth;
        geofs.controls.roll *= auth;
        geofs.controls.yaw *= auth;
        if (S.controlDamage > 0.4 && !v.groundContact) {
          const j = (S.controlDamage - 0.4) * 0.04;
          geofs.controls.roll += (Math.random() - 0.5) * j;
          geofs.controls.pitch += (Math.random() - 0.5) * j;
        }
      } catch (e) {}
    }

    if (v.groundContact && gearRetracted(typeof v.gearPosition === 'number' ? v.gearPosition : null) && v.kias > 5) {
      try {
        const rb = geofs.aircraft.instance.rigidBody;
        if (rb && typeof rb.getLinearVelocity === 'function') {
          const lv = rb.getLinearVelocity();
          rb.setLinearVelocity([lv[0] * 0.985, lv[1] * 0.985, lv[2] * 0.985]);
        }
      } catch (e) {}
    }
  }

  /* ------------------------------------------------------------------ *
   *  REPAIR
   * ------------------------------------------------------------------ */
  function resetDamage(msg) {
    if (S.crashed && !S.inReplay) logEvent('repair');
    stopScrape();
    clearFire();
    uncharAircraft();
    S.gearDownValue = null;
    S.crashed = false;
    S.damage = S.engineDamage = S.controlDamage = 0;
    S.hist.length = 0;
    S.wasOnGround = false;
    if (repairBtn) repairBtn.style.display = 'none';
    try { geofs.controls.brakes = 0; } catch (e) {}
    if (msg) toast(msg, '#2a2', 2500);
  }

  /* ------------------------------------------------------------------ *
   *  MAIN LOOP
   * ------------------------------------------------------------------ */
  /* ------------------------------------------------------------------ *
   *  REPLAY SUPPORT
   *
   *  While you fly, every crash and every repair is logged against GeoFS's own
   *  flight-recorder clock. In replay, the explosion, fire and charring appear
   *  at exactly the recorded moment, and the repair happens by itself at the
   *  recorded moment too (scrubbing back and forth keeps it in sync).
   * ------------------------------------------------------------------ */
  function recorder() {
    // `flight` can be a top-level let/const, which is NOT a property of window, so use the bare name first
    try { if (typeof flight !== 'undefined' && flight && flight.recorder) return flight.recorder; } catch (e) {}
    try { if (window.flight && window.flight.recorder) return window.flight.recorder; } catch (e) {}
    try { if (geofs.flight && geofs.flight.recorder) return geofs.flight.recorder; } catch (e) {}
    return null;
  }
  const inPlayback = () => { const r = recorder(); return !!(r && r.playing); };

  // GeoFS record time. During playback liveRecord holds the record currently being shown
  // (interpolated), so liveRecord.time is the exact replay position; while flying it is the
  // newest record. Falls back to the tape if liveRecord isn't available.
  function tapeNow() {
    const r = recorder();
    if (!r) return null;
    const tape = r.tape;
    const lr = r.liveRecord;
    const lastT = tape && tape.length ? tape[tape.length - 1].time : null;

    if (lr && typeof lr.time === 'number' && isFinite(lr.time)) {
      if (r.playing) return lr.time;
      return lastT !== null ? Math.max(lr.time, lastT) : lr.time;
    }
    if (!tape || !tape.length) return null;
    let i = r.playing ? Math.floor(Number(r.currentStep) || 0) : tape.length - 1;
    i = Math.max(0, Math.min(tape.length - 1, i));
    return tape[i] ? tape[i].time : null;
  }

  function tapeSpacing() {
    const t = recorder().tape;
    return t.length > 1 ? Math.max(1e-6, (t[t.length - 1].time - t[0].time) / (t.length - 1)) : 1;
  }

  function logEvent(type) {
    let pos = null;
    try { const l = geofs.aircraft.instance.llaLocation; pos = [l[0], l[1], l[2]]; } catch (e) {}
    const t = tapeNow();
    S.events.push({ t, type, pos });
    console.log('[Crash Physics] logged', type, 'at record time', t);
  }

  function trackTape() {          // live flying only: keep the log tidy and in step with the tape
    const r = recorder();
    if (!r || !r.tape || !r.tape.length) return;
    const first = r.tape[0].time, last = r.tape[r.tape.length - 1].time;
    if (S.lastTapeEnd !== null && last < S.lastTapeEnd) S.events = [];   // tape was cleared
    S.lastTapeEnd = last;
    while (S.events.length > 1 && S.events[1].t !== null && S.events[1].t <= first) S.events.shift();  // scrolled off the tape
  }

  function clearVisuals() {
    stopScrape();
    clearFire();
    uncharAircraft();
  }

  function replayShowCrash(quiet) {
    S.replayCrashed = true;
    if (typeof Cesium === 'undefined') return;
    charAircraft();
    if (quiet) { S.crashGeom = crashGeometry(); startFire(); }   // scrubbed in after the blast
    else explode();
  }

  function distToPos(pos) {
    try {
      const l = geofs.aircraft.instance.llaLocation;
      const dN = (l[0] - pos[0]) * 111000;
      const dE = (l[1] - pos[1]) * 111000 * Math.cos(l[0] * Math.PI / 180);
      const dU = l[2] - pos[2];
      return Math.sqrt(dN * dN + dE * dE + dU * dU);
    } catch (e) { return Infinity; }
  }

  function replaySync() {
    const T = tapeNow();
    const timed = S.events.filter(e => e.t !== null && e.t !== undefined);

    if (T !== null && timed.length) {
      let ev = null;
      for (const e of timed) { if (e.t <= T) ev = e; else break; }
      const want = !!ev && ev.type === 'crash';

      if (want && !S.replayCrashed) {
        replayShowCrash((T - ev.t) > 30 * tapeSpacing());
      } else if (!want && S.replayCrashed) {
        S.replayCrashed = false;
        clearVisuals();                     // the logged repair: automatic
      }
      return;
    }

    // fallback (no usable recorder clock): trigger on reaching the crash location
    const crash = [...S.events].reverse().find(e => e.type === 'crash' && e.pos);
    if (!crash) return;
    const d = distToPos(crash.pos);
    if (!S.replayCrashed && d < 40) replayShowCrash(false);
    else if (S.replayCrashed && d > 400) { S.replayCrashed = false; clearVisuals(); }
  }

  function replayTransition(pb) {
    console.log('[Crash Physics] replay', pb ? 'started' : 'ended', '| events logged:', S.events.length);
    S.inReplay = pb;
    try { S.lastAircraft = geofs.aircraft.instance; } catch (e) {}
    S.lastPos = null;                       // don't treat the jump in/out of replay as a teleport
    S.hist.length = 0;
    S.wasOnGround = false;
    S.replayCrashed = false;
    clearVisuals();
    if (pb) {
      if (repairBtn) repairBtn.style.display = 'none';
    } else if (S.crashed) {                 // back to the live wreck
      charAircraft();
      S.crashGeom = null;
      startFire();
      if (repairBtn) repairBtn.style.display = 'block';
    }
  }

  // The vehicle's display NAME only (not paths/categories, which can contain stray words and
  // wrongly disable crash physics on real aircraft).
  function vehicleLabel(ac) {
    const names = [];
    const push = v => { if (typeof v === 'string' && v.trim()) names.push(v.trim()); };
    try { if (ac.aircraftRecord) push(ac.aircraftRecord.name); } catch (e) {}
    try { if (ac.definition) push(ac.definition.name); } catch (e) {}
    try { push(ac.name); } catch (e) {}
    return Array.from(new Set(names)).join(' | ').toLowerCase();
  }

  function isExcluded(ac) {
    if (S.excludeFor === ac) return S.excludeResult;
    const label = vehicleLabel(ac);
    S.excludeFor = ac;
    S.excludeLabel = label;
    S.excludeResult = !!label && CFG.excludeRegex.test(label);
    console.log('[Crash Physics]', S.excludeResult ? 'DISABLED for non-aircraft:' : 'active for:', label || '(unnamed)');
    if (S.excludeResult) toast('Crash physics off for: ' + label, '#888', 3000);
    return S.excludeResult;
  }

  function tick() {
    if (!ready()) return;
    const ac = geofs.aircraft.instance;

    // not an aircraft (wingsuit, car, boat ...): no crash physics at all
    if (isExcluded(ac)) {
      S.lastAircraft = ac;
      if (S.crashed || S.damage > 0 || S.tinted.length || S.fx.length || S.scrape.length ||
          S.replayCrashed || (repairBtn && repairBtn.style.display !== 'none')) {
        S.replayCrashed = false;
        resetDamage();
        clearVisuals();
      }
      return;
    }

    // replay: show logged crash/repair events, run no live crash logic
    // (checked first so it works even if GeoFS pauses the sim during playback)
    const pb = inPlayback();
    if (pb !== S.inReplay) replayTransition(pb);
    if (S.inReplay) {
      S.lastAircraft = ac;
      replaySync();
      updateScrape(sample());
      return;
    }

    if (geofs.pause) return;

    if (CFG.autoResetOnAircraftChange && S.lastAircraft && S.lastAircraft !== ac) {
      resetDamage();
    }
    S.lastAircraft = ac;
    trackTape();

    // GeoFS "reset flight" / teleport: clear wreck state automatically
    try {
      const l = ac.llaLocation;
      if (l) {
        if (S.lastPos) {
          const dN = (l[0] - S.lastPos[0]) * 111000;
          const dE = (l[1] - S.lastPos[1]) * 111000 * Math.cos(l[0] * Math.PI / 180);
          const dU = l[2] - S.lastPos[2];
          if (Math.sqrt(dN * dN + dE * dE + dU * dU) > 150 &&
              (S.crashed || S.damage > 0 || S.tinted.length)) {
            resetDamage();
          }
        }
        S.lastPos = [l[0], l[1], l[2]];
      }
    } catch (e) {}

    const cur = sample();
    if (S.gearDownValue === null && cur.gear !== null && cur.ground && cur.kias < 3) {
      S.gearDownValue = cur.gear;
    }
    S.hist.push(cur);
    if (S.hist.length > 30) S.hist.shift();

    if (!S.crashed && cur.ground && !S.wasOnGround &&
        performance.now() - S.lastImpactTime > 1000) {
      evaluateTouchdown();
    }
    S.wasOnGround = cur.ground;

    evaluateDecel();
    updateScrape(cur);
    continuousEffects();
  }

  function init() {
    buildUI();
    setInterval(tick, Q.tick);
    requestAnimationFrame(freezeLoop);
    // type crashPhysicsDebug() in the browser console to see what replay sync can see
    window.crashPhysicsDebug = () => {
      const r = recorder();
      const info = {
        recorderFound: !!r,
        playing: r && r.playing,
        currentStep: r && r.currentStep,
        tapeLength: r && r.tape && r.tape.length,
        firstTime: r && r.tape && r.tape[0] && r.tape[0].time,
        lastTime: r && r.tape && r.tape.length && r.tape[r.tape.length - 1].time,
        tapeNow: r ? tapeNow() : null,
        events: S.events.slice(),
        inReplay: S.inReplay,
        replayCrashed: S.replayCrashed,
        crashed: S.crashed,
        vehicle: S.excludeLabel,
        crashPhysicsDisabled: S.excludeResult
      };
      console.log('[Crash Physics debug]', info);
      return info;
    };
    console.log('[GeoFS Crash Physics] v2.16.0 loaded');
  }

  const wait = setInterval(() => {
    if (ready() && document.body) {
      clearInterval(wait);
      init();
    }
  }, 500);
})();
