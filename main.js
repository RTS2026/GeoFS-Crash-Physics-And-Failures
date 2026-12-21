// ==UserScript==
// @name         GeoFS Realistic Crash Physics
// @namespace    https://geo-fs.com/
// @version      3.1.0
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
    maxBankAtContact: 30,       // deg
    maxPitchDownAtContact: 15,  // deg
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
    fireOpacity: 0.913,         // fire + smoke opacity (0..1): high = you can't see through it
    thickness: 1.6,             // fire/smoke density multiplier (lower it if you ever lag)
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
    failEng: {},           // engine name -> { idx, fx: [] }
    failGear: {},          // gear group key -> { hide, center }
    failSaved: [],         // original values to restore {tag,obj,key,val}
    failInfo: null,
    failGearCenter: null,
    renderHooked: false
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
    buildFailuresUI();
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
    try {
      const models = scanModels(ac.object3d || ac, 5);
      models.forEach(m => {
        const r = m.boundingSphere && m.boundingSphere.radius;
        if (r && isFinite(r)) L = Math.max(L, r * 1.8);
      });
    } catch (e) {}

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
    return { L, h: headingRad(), noseY, tailY, cockpit };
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

  // Cesium hides a particle system as soon as its bounding volume leaves the view or is judged
  // occluded. That volume ignores sprite size, so with big sprites the fire vanished at most
  // camera angles. Switch frustum/occlusion culling off for every effect we create.
  function disableCulling() {
    S.fx.forEach(ps => {
      try {
        const bc = ps._billboardCollection;
        if (!bc) return;
        Object.keys(bc).forEach(k => {
          if (/ommands$/.test(k) && Array.isArray(bc[k])) {
            bc[k].forEach(c => { if (c) c.cull = false; });
          }
        });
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
    const ps = new Cesium.ParticleSystem(opts);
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
        emitter: new Cesium.SphereEmitter(R), emissionRate: 0, bursts: burst(60),
        loop: false, lifetime: 1,
        startColor: new C(0.06, 0.05, 0.05, OP), endColor: new C(0.18, 0.17, 0.16, OP * 0.65),
        startScale: 1, endScale: 5,
        minimumParticleLife: 3, maximumParticleLife: 6,
        minimumSpeed: 4, maximumSpeed: 15, minSize: 18, maxSize: 30
      });
      // one-shot blast systems are finished after a few seconds; remove them
      const blast = S.fx.slice();
      setTimeout(() => removeSystems(blast), 9000);
    } catch (e) { console.warn('[Crash Physics] explosion failed', e); }

    setTimeout(() => { if (wrecked()) startFire(); }, 300);
  }

  // Fire from nose to tail, plus flames wrapped around the cockpit
  function startFire() {
    if (typeof Cesium === 'undefined') return;
    try {
      const C = Cesium.Color;
      const g = S.crashGeom || crashGeometry();

      // offsets are in aircraft-local coords; poseMatrix() orients them with the aircraft
      const at = (x, y, z) => Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3(x, y, z));

      const sc = Q.size, rt = Q.rate * CFG.thickness, OP = CFG.fireOpacity;
      const flame = (m, rate, big) => addSystem({
        follow: true,
        emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(32)),
        emitterModelMatrix: m, emissionRate: rate * rt,
        startColor: new C(1, 0.55, 0.1, OP), endColor: new C(0.8, 0.14, 0, OP * 0.8),
        startScale: 1.2, endScale: 2.8,
        minimumParticleLife: 0.9, maximumParticleLife: 2.0,
        minimumSpeed: 3, maximumSpeed: 8,
        minSize: (big ? 9 : 7) * sc, maxSize: (big ? 15 : 12) * sc
      });
      const core = (m, rate) => addSystem({
        follow: true,
        emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(20)),
        emitterModelMatrix: m, emissionRate: rate * rt,
        startColor: new C(1, 0.93, 0.6, OP), endColor: new C(1, 0.5, 0.03, OP * 0.8),
        startScale: 1, endScale: 1.8,
        minimumParticleLife: 0.5, maximumParticleLife: 1.2,
        minimumSpeed: 2, maximumSpeed: 6, minSize: 4.5 * sc, maxSize: 9 * sc
      });
      const smoke = (m, rate) => addSystem({
        follow: true,
        emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(20)),
        emitterModelMatrix: m, emissionRate: rate * rt * 1.4,
        startColor: new C(0.07, 0.065, 0.06, OP), endColor: new C(0.17, 0.16, 0.15, OP * 0.85),
        startScale: 1, endScale: 4.5,
        minimumParticleLife: 6, maximumParticleLife: 11,
        minimumSpeed: 6, maximumSpeed: 12, minSize: 14 * sc, maxSize: 26 * sc
      });

      // evenly spaced stations from tail to nose (count set by quality)
      const total = g.noseY - g.tailY;
      const n = Q.stations;
      for (let i = 0; i < n; i++) {
        const y = g.tailY + (i / (n - 1)) * total;
        const x = (i % 2 ? 0.9 : -0.9);
        flame(at(x, y, 0.9), 34, false);
        if (i % 2 === 0) core(at(-x * 0.5, y, 1.1), 20);
        if (i % 3 === 0) smoke(at(0, y, 3), 20);
      }

      // flames around the cockpit so you can see them from inside
      if (g.cockpit) {
        const [cx, cy, cz] = g.cockpit;
        const z = Math.max(0.5, Math.min(5, cz));
        [[-1.1, 0.8], [1.1, 0.8], [0, -1.6], [0, 2.0], [-1.1, -0.9], [1.1, -0.9]]
          .slice(0, Q.cockpit).forEach(o => flame(at(cx + o[0], cy + o[1], z - 0.2), 40, true));
        core(at(cx, cy, z), 24);
      } else {
        for (let k = 0; k < Q.cockpit; k++) {
          const y = g.noseY - (k / Math.max(1, Q.cockpit - 1)) * (total * 0.35);
          flame(at(k % 2 ? 1 : -1, y, 1.4), 40, true);
        }
      }
      hookFollow();

      // stop emitting after fireSeconds so a long session doesn't keep the GPU busy
      if (CFG.fireSeconds > 0) {
        clearTimeout(S.fireTimer);
        S.fireTimer = setTimeout(() => {
          S.fxFollow.forEach(ps => { try { ps.emissionRate = 0; } catch (e) {} });
          setTimeout(() => { if (wrecked()) { removeSystems(S.fx.slice()); S.fxFollow = []; } }, 12000);
        }, CFG.fireSeconds * 1000);
      }
    } catch (e) { console.warn('[Crash Physics] fire failed', e); }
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
        let y = g.tailY + (0.3 + 0.4 * (n === 1 ? 0.5 : i / (n - 1))) * total;
        let px = (i % 2 ? 0.7 : -0.7);
        if (S.failGearCenter) { px = S.failGearCenter[0]; y = S.failGearCenter[1] + (i - (n - 1) / 2) * 0.8; }
        const ps = addSystem({     // sparks
          follow: true,
          emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(55)),
          emitterModelMatrix: Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3(px, y, z)),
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
        emitterModelMatrix: Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3(S.failGearCenter ? S.failGearCenter[0] : 0, S.failGearCenter ? S.failGearCenter[1] : g.tailY + 0.5 * total, z)),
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
    const on = !wrecked() && cur.ground && (gearRetracted(cur.gear) || gearFailedAny()) && cur.kias > 8;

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

    if (!gearRetracted(pre.gear) && gearFailedAny() && pre.kias > CFG.gearUpScrapeSpeed) {
      severity += 0.12 + Math.min(0.15, pre.kias / 1000);
      other = true;
      reasons.push('Gear failure landing');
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
    else if (S.fx.length) disableCulling();
    if (!S.renderHooked) applyGearHide();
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
    clearFailures();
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
   *  FAILURES TAB
   *    - engine failure: that engine stops producing thrust, catches fire
   *    - landing-gear failure (nose / left / right, each separate): the gear
   *      disappears and loses all support, so the aircraft sags and tilts onto
   *      the side where the gear failed
   * ------------------------------------------------------------------ */
  let failTab = null, failPanel = null;

  const defOf = ac => { const d = ac.definition; return Array.isArray(d) ? d[0] : d; };
  const defParts = ac => { const d = defOf(ac); return d && Array.isArray(d.parts) ? d.parts : []; };

  // position of a part relative to the aircraft origin (sums the parent chain)
  function partOffset(p, map) {
    let x = 0, y = 0, z = 0, cur = p, n = 0;
    while (cur && n++ < 12) {
      const pos = cur.position;
      if (Array.isArray(pos)) { x += pos[0] || 0; y += pos[1] || 0; z += pos[2] || 0; }
      cur = cur.parent ? map[cur.parent] : null;
    }
    return [x, y, z];
  }

  /* ---------- where each engine really is, depending on the aircraft ----------
   * GeoFS engine parts often sit at the model origin (the fuselage), so for known aircraft we use
   * their real layout instead. Positions are fractions of fuselage length L / half-span.
   * `cls` picks the layout; the number of engines comes from the aircraft itself, so
   * A320 -> 2 engines under the wings, A380 -> 4, MD-11 -> 3 (2 wing + 1 tail), etc.   */
  const ENGINE_TABLE = [
    // regex on the aircraft name                                                   layout        engines
    { re: /a380|a-380|747|b-?747|a340|a-340|a346|a345|il-?76|c-?17|c-?5\b|galaxy|a400|an-?124/, cls: 'wingJet', n: 4 },
    { re: /md-?11|dc-?10|l-?1011|tristar/,                                                      cls: 'tri',     n: 3 },
    { re: /727|b-?727|tu-?154|trident/,                                                         cls: 'tri',     n: 3 },
    { re: /md-?8\d|md-?9\d|dc-?9|crj|erj|embraer ?1[2-4]\d|learjet|citation|gulfstream|challenger|global ?\d|falcon ?\d|hawker|phenom|hondajet|vision jet|fokker|tu-?134|il-?62|yak-?4\d/, cls: 'rear', n: 2 },
    { re: /atr|dash ?8|dhc-?[5-8]|q400|king ?air|c-?130|saab ?(340|2000)|do ?228|twin otter|pc-?12|tbm|caravan|baron|seneca|duke|c-?310/, cls: 'wingProp', n: 2 },
    { re: /f-?(4|5|14|15|16|18|22|35)\b|f\/a-?18|hornet|tomcat|eagle|raptor|lightning|mig-?\d|su-?\d|typhoon|eurofighter|rafale|gripen|harrier|tornado|phantom|a-?10|thunderbolt|jas ?39/, cls: 'fighter', n: 2 },
    { re: /a3[12]\d|a-?3[12]\d|a220|a-?220|a33\d|a35\d|a300|a310|73\d|b-?73\d|75\d|b-?75\d|76\d|b-?76\d|77\d|b-?77\d|78\d|b-?78\d|e1[79]\d|e2\d\d|embraer ?1[79]\d|mc-?21|c919|ssj|superjet|il-?96|an-?148|b717|717|dc-?8|comac|airbus|boeing|a2\d\d/, cls: 'wingJet', n: 2 }
  ];

  function layoutPositions(cls, n, L, half) {
    const out = [];
    const swept = x => 0.07 * L - 0.45 * Math.abs(x);       // engines sit ahead of / along a swept wing
    const wingPair = (k, f0, f1, zf, yfn) => {              // k engines per side, spread between fractions of half-span
      for (let j = 0; j < k; j++) {
        const f = k === 1 ? f0 : f0 + (f1 - f0) * j / (k - 1);
        const x = f * half;
        [-x, x].forEach(xx => out.push([xx, yfn(xx), zf * L]));
      }
    };
    switch (cls) {
      case 'wingJet':
        wingPair(Math.max(1, Math.floor(n / 2)), 0.31, 0.62, -0.035, swept);
        if (n % 2) out.push([0, -0.42 * L, 0.10 * L]);
        break;
      case 'tri':
        wingPair(Math.max(1, Math.floor((n - 1) / 2)), 0.33, 0.6, -0.035, swept);
        out.push([0, -0.42 * L, 0.10 * L]);                  // tail-mounted centre engine
        break;
      case 'rear':
        if (n === 1) out.push([0, -0.34 * L, 0.015 * L]);
        else for (let j = 0; j < Math.floor(n / 2); j++) { const x = (0.062 + j * 0.05) * L; out.push([-x, -0.34 * L, 0.015 * L], [x, -0.34 * L, 0.015 * L]); }
        break;
      case 'wingProp':
        if (n === 1) out.push([0, 0.40 * L, 0]);
        else wingPair(Math.max(1, Math.floor(n / 2)), 0.28, 0.6, -0.01, () => 0.08 * L);
        if (n % 2 && n > 1) out.push([0, 0.40 * L, 0]);
        break;
      case 'fighter':
        if (n === 1) out.push([0, -0.30 * L, 0]);
        else [-1, 1].forEach(sd => out.push([sd * 0.06 * L, -0.30 * L, 0]));
        break;
      case 'prop':
        out.push([0, 0.40 * L, 0]);
        break;
      default:
        out.push([0, -0.30 * L, 0]);
    }
    return out.sort((a, b) => a[0] - b[0]).slice(0, Math.max(n, 1));
  }

  // wingspan + fuselage length, estimated once per aircraft
  function aircraftDims(ac, info) {
    if (info.dims) return info.dims;
    const g = crashGeometry();
    let half = 0;
    try {
      const xs = [];
      info.parts.forEach(pt => {
        if (pt && /wing|aileron|flap|slat|spoiler/i.test(pt.name || '') && Array.isArray(pt.position)) xs.push(Math.abs(pt.position[0] || 0));
      });
      if (xs.length && Math.max(...xs) > 1.5) half = Math.max(...xs) * 1.2;
    } catch (e) {}
    if (!half) {
      let r = 0;
      try { scanModels(ac.object3d || ac, 5).forEach(m => { const rr = m.boundingSphere && m.boundingSphere.radius; if (rr && isFinite(rr)) r = Math.max(r, rr); }); } catch (e) {}
      half = r ? r * 0.9 : g.L * 0.45;
    }
    info.dims = { L: g.L, half: Math.max(3, Math.min(45, half)) };
    return info.dims;
  }

  // decide where each engine's fire goes (sets e.pos)
  function assignEnginePositions(ac, info) {
    const n = info.engines.length;
    if (!n) return;
    const label = vehicleLabel(ac);
    const { L, half } = aircraftDims(ac, info);
    const named = ENGINE_TABLE.find(r => r.re.test(label));
    const defClustered = info.engines.every(e => Math.abs(e.off[0]) < Math.max(1.2, 0.05 * half)) &&
                         (n > 1 || Math.hypot(info.engines[0].off[0], info.engines[0].off[1]) < 0.1 * L);

    let cls = named ? named.cls : null, why = 'aircraft name';
    if (!cls && defClustered) {                    // definition says "at the origin": fall back on engine count
      why = 'engine count';
      cls = n === 1 ? (L >= 22 ? 'fighter' : 'prop')
          : n === 2 ? (L >= 20 ? 'wingJet' : 'wingProp')
          : n === 3 ? 'tri' : 'wingJet';
    }
    if (cls) {
      const pos = layoutPositions(cls, n, L, half);
      info.engines.forEach((e, i) => { e.pos = pos[Math.min(i, pos.length - 1)]; });
      console.log('[Crash Physics] engine layout:', cls, '(' + n + ' engines) from', why, 'for "' + label + '"',
                  named && named.n !== n ? '| note: expected ' + named.n + ' engines' : '');
    } else {
      info.engines.forEach(e => { e.pos = e.off.slice(); });   // trust the aircraft definition
      console.log('[Crash Physics] engine positions from the aircraft definition for "' + label + '"');
    }
    info.engines.forEach(e => { e.pos = [e.pos[0], e.pos[1], e.pos[2]]; });
  }

  // engines + gear layout of the current aircraft (cached per aircraft)
  function failInfo(ac) {
    if (S.failInfo && S.failInfo.ac === ac) return S.failInfo;
    const parts = defParts(ac), map = {};
    parts.forEach(p => { if (p && p.name) map[p.name] = p; });

    // engines (idx = order in the definition, which is the order of ac.engines)
    const engines = parts.filter(p => p && p.type === 'engine')
      .map((p, idx) => ({ name: p.name, def: p, idx, off: partOffset(p, map) }))
      .sort((a, b) => a.off[0] - b.off[0]);
    engines.forEach((e, i) => {
      const n = engines.length;
      e.label = n === 1 ? 'Engine'
        : n === 2 ? (i === 0 ? 'Left engine' : 'Right engine')
        : 'Engine ' + (i + 1) + (e.off[0] < -0.5 ? ' (left)' : e.off[0] > 0.5 ? ' (right)' : ' (centre)');
    });

    // gear groups from the wheel parts
    const wheels = parts.filter(p => p && (p.type === 'wheel' || p.type === 'pad') && p.suspension)
      .map(p => ({ p, off: partOffset(p, map) }));
    const gear = {};
    if (wheels.length) {
      const maxAbsX = Math.max(...wheels.map(w => Math.abs(w.off[0])), 0);
      const cx = Math.max(0.4, maxAbsX * 0.15);
      const meanY = wheels.reduce((a, w) => a + w.off[1], 0) / wheels.length;
      const mk = (key, label, ws, test) => {
        if (!ws.length) return;
        const c = [ws.reduce((a, w) => a + w.off[0], 0) / ws.length, ws.reduce((a, w) => a + w.off[1], 0) / ws.length];
        gear[key] = { key, label, wheels: ws, test, center: c };
      };
      const side = wheels.filter(w => Math.abs(w.off[0]) > cx);
      const centre = wheels.filter(w => Math.abs(w.off[0]) <= cx);
      mk('nose', 'Nose gear', centre.filter(w => w.off[1] >= meanY), o => Math.abs(o[0]) <= cx && o[1] >= meanY);
      mk('left', 'Left main gear', side.filter(w => w.off[0] < 0), o => o[0] < -cx);
      mk('right', 'Right main gear', side.filter(w => w.off[0] > 0), o => o[0] > cx);
      if (side.length) mk('tail', 'Tail wheel', centre.filter(w => w.off[1] < meanY), o => Math.abs(o[0]) <= cx && o[1] < meanY);
    }
    S.failInfo = { ac, parts, map, engines, gear };
    try { assignEnginePositions(ac, S.failInfo); }
    catch (e) { engines.forEach(en => { en.pos = en.off.slice(); }); console.warn('[Crash Physics] engine layout failed', e); }
    return S.failInfo;
  }

  function saveSet(tag, obj, key, val) {
    if (!obj || typeof obj !== 'object' || !(key in obj)) return;
    if (S.failSaved.some(s => s.obj === obj && s.key === key)) return;   // same object reached twice
    S.failSaved.push({ tag, obj, key, val: obj[key] });
    try { obj[key] = val; } catch (e) {}
  }
  function restoreTag(tag) {
    S.failSaved = S.failSaved.filter(sv => {
      if (sv.tag !== tag) return true;
      try { sv.obj[sv.key] = sv.val; } catch (e) {}
      return false;
    });
  }

  /* ---------- engines ---------- */
  function startEngineFx(e) {
    if (typeof Cesium === 'undefined' || !S.failEng[e.name]) return;
    try {
      const C = Cesium.Color, OP = CFG.fireOpacity, sc = Q.size, rt = Q.rate * CFG.thickness;
      const m = Cesium.Matrix4.fromTranslation(new Cesium.Cartesian3(e.pos[0], e.pos[1], e.pos[2] + 0.2));
      const mk = o => { const ps = addSystem(o); if (ps) S.failEng[e.name].fx.push(ps); };
      mk({   // flames
        follow: true, emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(25)),
        emitterModelMatrix: m, emissionRate: 70 * rt,
        startColor: new C(1, 0.55, 0.1, OP), endColor: new C(0.8, 0.14, 0, OP * 0.8),
        startScale: 1.2, endScale: 2.4, minimumParticleLife: 0.8, maximumParticleLife: 1.8,
        minimumSpeed: 3, maximumSpeed: 8, minSize: 4 * sc, maxSize: 8 * sc
      });
      mk({   // hot core
        follow: true, emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(15)),
        emitterModelMatrix: m, emissionRate: 35 * rt,
        startColor: new C(1, 0.93, 0.6, OP), endColor: new C(1, 0.5, 0.03, OP * 0.8),
        startScale: 1, endScale: 1.6, minimumParticleLife: 0.5, maximumParticleLife: 1.1,
        minimumSpeed: 2, maximumSpeed: 6, minSize: 2.5 * sc, maxSize: 5 * sc
      });
      mk({   // smoke trail
        follow: true, emitter: new Cesium.ConeEmitter(Cesium.Math.toRadians(20)),
        emitterModelMatrix: m, emissionRate: 22 * rt,
        startColor: new C(0.07, 0.065, 0.06, OP), endColor: new C(0.17, 0.16, 0.15, OP * 0.85),
        startScale: 1, endScale: 4, minimumParticleLife: 5, maximumParticleLife: 9,
        minimumSpeed: 3, maximumSpeed: 8, minSize: 7 * sc, maxSize: 14 * sc
      });
      hookFollow();
    } catch (err) { console.warn('[Crash Physics] engine fire failed', err); }
  }

  function engineFail(e) {
    const ac = geofs.aircraft.instance, tag = 'eng:' + e.name;
    if (S.failEng[e.name]) return;
    const inst = ac.parts && ac.parts[e.name];
    [e.def, inst, inst && inst.definition].forEach(o =>
      ['thrust', 'afterBurnerThrust', 'reverseThrust'].forEach(k => saveSet(tag, o, k, 0)));
    S.failEng[e.name] = { idx: e.idx, fx: [] };
    startEngineFx(e);
    enforceEngines();
  }

  function engineRestore(name) {
    const f = S.failEng[name];
    if (!f) return;
    restoreTag('eng:' + name);
    removeSystems(f.fx.slice());
    delete S.failEng[name];
  }

  // keep failed engines off; if every engine has failed the aircraft can't restart any of them
  function enforceEngines() {
    const names = Object.keys(S.failEng);
    if (!names.length || !ready()) return;
    try {
      const ac = geofs.aircraft.instance, info = failInfo(ac);
      if (Array.isArray(ac.engines)) {
        names.forEach(n => { const en = ac.engines[S.failEng[n].idx]; if (en) { en.on = false; if ('thrust' in en) en.thrust = 0; } });
      }
      if (names.length >= info.engines.length) killEngines();
    } catch (e) {}
  }

  function rebuildFailureFx() {   // after a replay (which clears all effects)
    if (!ready()) return;
    try {
      const info = failInfo(geofs.aircraft.instance);
      info.engines.forEach(e => { if (S.failEng[e.name]) { S.failEng[e.name].fx = []; startEngineFx(e); } });
    } catch (e) {}
  }

  /* ---------- landing gear ---------- */
  function gearFailedAny() { return Object.keys(S.failGear).length > 0; }

  // every part that makes up this gear: wheels, their struts (never the fuselage), children, linkages
  function gearPartNames(g, info) {
    const { parts, map, gear } = info;
    const names = new Set(g.wheels.map(w => w.p.name));
    const childrenOf = {};
    parts.forEach(p => { if (p && p.parent) (childrenOf[p.parent] = childrenOf[p.parent] || []).push(p.name); });
    const allWheels = new Set();
    Object.keys(gear).forEach(k => gear[k].wheels.forEach(w => allWheels.add(w.p.name)));
    const wheelDesc = (n, acc) => { (childrenOf[n] || []).forEach(c => { if (allWheels.has(c)) acc.push(c); wheelDesc(c, acc); }); return acc; };
    const mine = new Set(names);

    g.wheels.forEach(w => {   // struts above the wheel, as long as they serve only this gear
      let cur = w.p, n = 0;
      while (cur && cur.parent && n++ < 8) {
        const par = map[cur.parent];
        if (!par || par.type === 'root' || par.type === 'frame' || !par.parent) break;
        const ws = wheelDesc(par.name, []).concat(allWheels.has(par.name) ? [par.name] : []);
        if (ws.length && ws.every(x => mine.has(x))) names.add(par.name); else break;
        cur = par;
      }
    });
    const stack = Array.from(names);   // everything attached below them
    while (stack.length) {
      const n = stack.pop();
      (childrenOf[n] || []).forEach(c => { if (!names.has(c)) { names.add(c); stack.push(c); } });
    }
    parts.forEach(pt => {      // separate strut / link parts on the same side
      if (!pt || names.has(pt.name) || pt.type === 'root' || pt.type === 'frame') return;
      if (!/gear|strut|oleo|bogie|axle|tire|tyre|wheel|brake|torque|scissor/i.test(pt.name)) return;
      if (/door|light|lamp|hatch|bay/i.test(pt.name)) return;
      if (g.test(partOffset(pt, map))) names.add(pt.name);
    });
    return Array.from(names);
  }

  // look up (once) the 3D nodes/models to hide for these parts
  function buildHideList(names, info) {
    const ac = geofs.aircraft.instance;
    const h = { models: [], nodes: [], o3d: [] };
    try {
      const rootPart = info.parts.find(p => p && p.type === 'root') || info.parts.find(p => p && !p.parent);
      const rootModels = new Set();
      const ri = rootPart && ac.parts && ac.parts[rootPart.name];
      if (ri && ri.object3d) scanModels(ri.object3d, 4).forEach(m => rootModels.add(m));
      let mainModels = Array.from(rootModels);
      if (!mainModels.length) {   // fall back to the biggest model on the aircraft
        const all = scanModels(ac.object3d || ac, 4);
        all.sort((a, b) => ((b.boundingSphere && b.boundingSphere.radius) || 0) - ((a.boundingSphere && a.boundingSphere.radius) || 0));
        mainModels = all.slice(0, 1);
        mainModels.forEach(m => rootModels.add(m));
      }
      names.forEach(n => {
        const def = info.map[n], inst = ac.parts && ac.parts[n];
        if (inst && inst.object3d) {
          h.o3d.push(inst.object3d);
          scanModels(inst.object3d, 3).forEach(m => { if (!rootModels.has(m)) h.models.push(m); });
        }
        if (def && def.node) {
          mainModels.forEach(m => {
            try { const nd = typeof m.getNode === 'function' ? m.getNode(def.node) : null; if (nd) h.nodes.push(nd); } catch (e) {}
          });
        }
      });
    } catch (e) { console.warn('[Crash Physics] gear hide lookup failed', e); }
    return h;
  }

  function setGearVisible(v) {
    Object.keys(S.failGear).forEach(k => {
      const h = S.failGear[k].hide;
      if (!h) return;
      h.models.forEach(m => { try { m.show = v; } catch (e) {} });
      h.nodes.forEach(n => { try { n.show = v; } catch (e) {} });
      h.o3d.forEach(o => { try { if (typeof o.setVisibility === 'function') o.setVisibility(v); } catch (e) {} });
    });
  }

  // runs every frame after GeoFS has animated the gear, so our "hidden" always wins
  function applyGearHide() {
    if (S.inReplay || !Object.keys(S.failGear).length) return;
    setGearVisible(false);
  }

  function hookRender() {
    if (S.renderHooked) return;
    try {
      const scene = getScene();
      if (scene && scene.preRender) { scene.preRender.addEventListener(applyGearHide); S.renderHooked = true; }
    } catch (e) {}
  }

  function updateFailCenter() {
    const ks = Object.keys(S.failGear);
    S.failGearCenter = ks.length ? S.failGear[ks[0]].center : null;
  }

  function gearFail(g) {
    const ac = geofs.aircraft.instance, info = failInfo(ac), tag = 'gear:' + g.key;
    if (S.failGear[g.key]) return;
    g.wheels.forEach(w => {   // remove all support from the wheels of this gear
      const inst = ac.parts && ac.parts[w.p.name];
      [w.p, inst, inst && inst.definition].forEach(o => {
        if (!o) return;
        if (o.suspension) { saveSet(tag, o.suspension, 'stiffness', 0); saveSet(tag, o.suspension, 'damping', 0); }
        if (Array.isArray(o.collisionPoints)) saveSet(tag, o, 'collisionPoints', []);
      });
    });
    try {
      if (Array.isArray(ac.suspensions)) ac.suspensions.forEach(su => {
        const nm = su && (su.name || (su.part && su.part.name));
        if (g.wheels.some(w => w.p.name === nm)) { saveSet(tag, su, 'stiffness', 0); saveSet(tag, su, 'damping', 0); }
      });
    } catch (e) {}
    const names = gearPartNames(g, info);
    S.failGear[g.key] = { names, hide: buildHideList(names, info), center: g.center };
    updateFailCenter();
    applyGearHide();
  }

  function gearRestore(key) {
    const f = S.failGear[key];
    if (!f) return;
    restoreTag('gear:' + key);
    try { setGearVisible(true); } catch (e) {}
    delete S.failGear[key];
    updateFailCenter();
    // hide again whatever is still failed
    applyGearHide();
  }

  function clearFailures() {
    Object.keys(S.failEng).forEach(engineRestore);
    Object.keys(S.failGear).forEach(gearRestore);
    S.failSaved.forEach(sv => { try { sv.obj[sv.key] = sv.val; } catch (e) {} });
    S.failSaved = [];
    S.failInfo = null;
    S.failGearCenter = null;
    renderFailuresPanel();
  }

  /* ---------- the tab ---------- */
  function buildFailuresUI() {
    failTab = document.createElement('button');
    failTab.textContent = 'Failures';
    Object.assign(failTab.style, {
      position: 'fixed', left: '0', top: '38%', padding: '7px 11px 7px 9px',
      font: '600 12px system-ui, sans-serif', color: '#fff',
      background: 'rgba(25,25,25,.92)', border: '1px solid #888', borderLeft: 'none',
      borderRadius: '0 7px 7px 0', cursor: 'pointer', zIndex: 99999, display: 'none'
    });
    failPanel = document.createElement('div');
    Object.assign(failPanel.style, {
      position: 'fixed', left: '10px', top: '38%', width: '190px', padding: '8px 9px 9px',
      font: '12px system-ui, sans-serif', color: '#fff', background: 'rgba(20,20,20,.94)',
      border: '1px solid #666', borderRadius: '8px', zIndex: 99999, display: 'none'
    });
    failPanel.addEventListener('click', e => e.stopPropagation());
    failPanel.addEventListener('keydown', e => e.stopPropagation());
    failTab.addEventListener('click', e => {
      e.stopPropagation();
      failPanel.style.display = failPanel.style.display === 'none' ? 'block' : 'none';
      positionFailPanel();
      renderFailuresPanel();
    });
    document.body.appendChild(failPanel);
    document.body.appendChild(failTab);
  }

  // visibility that works both for the docked bottom-bar button and the floating fallback
  function failTabVisible(v) {
    if (!failTab) return;
    failTab.__want = v;
    failTab.style.display = v ? (failTab.__docked ? '' : 'block') : 'none';
    if (!v && failPanel) failPanel.style.display = 'none';
  }

  // Put the button in GeoFS's bottom bar next to the other buttons (Livery selector, extra vehicles ...),
  // copying their look. Until that bar exists, the floating tab on the left edge is used instead.
  function dockFailTab() {
    if (!failTab) return;
    if (failTab.__docked && document.body.contains(failTab)) return;
    const sample = Array.from(document.querySelectorAll('.geofs-ui-bottom button, .geofs-ui-bottom .mdl-button'))
      .find(b => b !== failTab && b.offsetParent !== null);
    if (!sample || !sample.parentElement) return;
    const host = sample.parentElement;
    failTab.removeAttribute('style');
    failTab.className = sample.className.replace(/\bgeofs-hidden\b/g, '').trim();
    failTab.title = 'Failures';
    const icon = sample.querySelector('i.material-icons, .material-icons');
    failTab.innerHTML = (icon ? '<i class="material-icons" style="vertical-align:middle;margin-right:3px">warning</i>' : '') + 'Failures';
    host.appendChild(failTab);
    failTab.__docked = true;
    failTabVisible(failTab.__want !== false && !!failTab.__want);
  }

  function positionFailPanel() {
    if (!failTab || !failPanel) return;
    if (failTab.__docked) {
      const r = failTab.getBoundingClientRect();
      failPanel.style.left = Math.max(6, Math.min(window.innerWidth - 205, r.left)) + 'px';
      failPanel.style.top = 'auto';
      failPanel.style.bottom = (window.innerHeight - r.top + 8) + 'px';
    } else {
      failPanel.style.left = '10px';
      failPanel.style.top = '38%';
      failPanel.style.bottom = 'auto';
    }
  }

  function renderFailuresPanel() {
    if (!failPanel || failPanel.style.display === 'none') return;
    failPanel.innerHTML = '';
    positionFailPanel();
    if (!ready()) return;
    const info = failInfo(geofs.aircraft.instance);

    const head = t => {
      const d = document.createElement('div');
      d.textContent = t;
      Object.assign(d.style, { font: '700 10px system-ui, sans-serif', letterSpacing: '.08em', color: '#aaa', margin: '8px 0 3px' });
      failPanel.appendChild(d);
    };
    const note = t => {
      const d = document.createElement('div');
      d.textContent = t;
      Object.assign(d.style, { color: '#999', fontSize: '11px', padding: '2px 0' });
      failPanel.appendChild(d);
    };
    const btn = (label, active, fn) => {
      const b = document.createElement('button');
      b.textContent = (active ? '\u2715 ' : '') + label + (active ? ' \u2014 failed' : '');
      Object.assign(b.style, {
        display: 'block', width: '100%', margin: '3px 0 0', padding: '5px 8px', textAlign: 'left',
        font: '12px system-ui, sans-serif', color: '#fff', cursor: 'pointer', borderRadius: '5px',
        background: active ? '#7a1f1f' : '#2b2b2b', border: '1px solid ' + (active ? '#c44' : '#555')
      });
      b.addEventListener('click', e => { e.stopPropagation(); fn(); renderFailuresPanel(); });
      failPanel.appendChild(b);
    };

    head('ENGINE FAILURE');
    if (!info.engines.length) note('No engines found');
    else {
      if (info.engines.length > 1) {
        const allOn = info.engines.every(e => S.failEng[e.name]);
        btn('All engines', allOn, () => {
          if (allOn) info.engines.forEach(e => engineRestore(e.name));
          else { info.engines.forEach(engineFail); toast('<span style="color:#ff8866">ALL ENGINES FAILED</span>', '#c00', 3500); }
        });
      }
      info.engines.forEach(e => btn(e.label, !!S.failEng[e.name], () => {
        if (S.failEng[e.name]) engineRestore(e.name);
        else { engineFail(e); toast('<span style="color:#ff8866">' + e.label + ' failure</span><br><span style="font-weight:400;font-size:13px">engine out, on fire</span>', '#c00', 3500); }
      }));
    }

    head('LANDING GEAR FAILURE');
    const keys = ['nose', 'left', 'right', 'tail'].filter(k => info.gear[k]);
    if (!keys.length) note('No landing gear found');
    keys.forEach(k => {
      const g = info.gear[k];
      btn(g.label, !!S.failGear[k], () => {
        if (S.failGear[k]) gearRestore(k);
        else { gearFail(g); toast('<span style="color:#ffaa33">' + g.label + ' failure</span><br><span style="font-weight:400;font-size:13px">gear collapsed</span>', '#e80', 3500); }
      });
    });

    head('');
    btn('Repair all failures', false, () => { clearFailures(); toast('Failures repaired', '#2a2', 2000); });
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
    failTabVisible(!pb);
    if (pb) setGearVisible(true);           // replays show the aircraft as it was recorded
    else rebuildFailureFx();                // back to live flying: bring engine fires back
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
      failTabVisible(false);
      if (S.crashed || S.damage > 0 || S.tinted.length || S.fx.length || S.scrape.length ||
          Object.keys(S.failEng).length || Object.keys(S.failGear).length ||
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
    if (failTab && failTab.style.display === 'none') failTabVisible(true);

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
    enforceEngines();
    updateScrape(cur);
    continuousEffects();
  }

  function init() {
    buildUI();
    setInterval(tick, Q.tick);
    setInterval(hookRender, 1000);
    setInterval(dockFailTab, 1000);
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
    console.log('[GeoFS Crash Physics] v3.1.0 loaded');
  }

  const wait = setInterval(() => {
    if (ready() && document.body) {
      clearInterval(wait);
      init();
    }
  }, 500);
})();
