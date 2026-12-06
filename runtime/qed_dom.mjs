import { mkOk, PUnit } from './qed_rt.mjs';

const ok = mkOk, okU = () => ok(PUnit), safe = (fn) => { try { fn(); } catch (_) {} };
const Q = () => { const g = (globalThis.__qed ||= {}); if (!g.tmpls) { g.nodes ||= [null]; g.free ||= []; g.sig ||= new Map(); g.sigVals ||= new Map(); g.sigEv ||= new Map(); g.tmpls = [null]; } return g; };
const elOf = (i) => Q().nodes[i], byId = (id) => document.getElementById(id), isEl = (el) => el?.nodeType === 1, hasA = (el, k) => el.hasAttribute(k);

const SVG_NS = 'http://www.w3.org/2000/svg', XLINK_NS = 'http://www.w3.org/1999/xlink', XML_NS = 'http://www.w3.org/XML/1998/namespace';
const attrNS = (k) => k.startsWith('xlink:') ? XLINK_NS : k.startsWith('xml:') ? XML_NS : null;
const attrLocal = (k) => k.slice(k.indexOf(':') + 1);
const setAttr = (el, k, v, ns, loc) => ns ? (el.getAttributeNS(ns, loc) !== v && el.setAttributeNS(ns, k, v)) : (el.getAttribute(k) !== v && el.setAttribute(k, v));
const remAttr = (el, k, ns = attrNS(k)) => ns ? el.removeAttributeNS(ns, attrLocal(k)) : el.removeAttribute(k);

const managedAttrs = new WeakMap(), EMPTY_SET = new Set();
const allocSlot = (el, N, F) => { const slot = F.length > 0 ? F.pop() : N.length; N[slot] = el; return (el.__qedId = slot); };
const nodeId = (el) => { if (!el) return 0; const g = Q(), N = g.nodes, id = el.__qedId; return (id !== undefined && N[id] === el) ? id : allocSlot(el, N, g.free); };
const freeSlot = (cur, N, F) => { const id = cur.__qedId; if (id !== undefined && N[id] === cur) { N[id] = null; cur.__qedId = undefined; F.push(id); } };
const closeDlg = (el) => { el.__qedClosing = true; el.addEventListener?.('close', () => { el.__qedClosing = false; }, { once: true }); safe(() => el.close?.()); };
const setPopover = (el, on) => { const open = el.matches?.(':popover-open'); if (on && !open) safe(() => el.showPopover?.()); else if (!on && open) safe(() => el.hidePopover?.()); };
const dropOne = (cur, { nodes, free, sig, sigVals }) => {
  freeSlot(cur, nodes, free);
  if (cur.localName === 'dialog' && cur.open) closeDlg(cur);
  const s = cur.__qedSigs;
  if (s) { for (const k of s) if (sig.get(k)?.el === cur) { sig.delete(k); sigVals.delete(k); } cur.__qedSigs = undefined; }
};
const dropNode = (el) => {
  if (!el) return;
  const g = Q();
  if (el.__qedTmpl) { freeSlot(el, g.nodes, g.free); el.__qedSlots = undefined; return; }
  if (!el.firstChild) return dropOne(el, g);
  for (const q = [el]; q.length > 0; ) { const cur = q.pop(); dropOne(cur, g); if (cur.childNodes) for (let i = 0; i < cur.childNodes.length; i++) q.push(cur.childNodes[i]); }
};

const SYNC_ATTRS = new Set(['data-qed-modal', 'closedby', 'popover', 'data-qed-popover-open', 'data-qed-toasts', 'name', 'open', 'aria-live']);
let detailsNameInit = false;
const ensureDetailsName = () => {
  const D = globalThis.HTMLDetailsElement;
  if (detailsNameInit || typeof document === 'undefined' || !D || Object.hasOwn(D.prototype, 'name')) return;
  detailsNameInit = true;
  document.addEventListener('toggle', ({ target: d }) => {
    const nm = d instanceof D && d.open ? d.getAttribute('name') : null; if (!nm) return;
    const esc = globalThis.CSS?.escape?.(nm) ?? nm.replace(/["\\]/g, '\\$&');
    for (const o of document.querySelectorAll?.(`details[name="${esc}"]`) || []) if (o !== d && o.open) o.open = false;
  }, true);
};
const toastText = (n) => {
  if (!n) return '';
  if (n.nodeType === 3) return (n.nodeValue || '').trim();
  if (n.nodeType !== 1 || n.localName === 'button' || n.getAttribute?.('aria-hidden') === 'true') return '';
  const xs = []; for (let i = 0; i < n.childNodes.length; i++) { const t = toastText(n.childNodes[i]); if (t) xs.push(t); }
  return xs.join(' ');
};
const syncToasts = (el) => {
  if (!isEl(el) || !el.hasAttribute?.('data-qed-toasts')) return;
  const hasNotify = typeof document !== 'undefined' && typeof document.ariaNotify === 'function', hasKids = el.childNodes.length > 0;
  if (hasNotify && hasA(el, 'aria-live')) el.removeAttribute('aria-live');
  setPopover(el, el.isConnected && hasKids);
  if (el.isConnected && hasKids && hasNotify) for (const k of el.childNodes) if (!k.__qedNotified) {
    k.__qedNotified = true;
    const prio = k.getAttribute?.('role') === 'alert' ? 'high' : 'normal'; k.removeAttribute?.('role');
    const t = toastText(k); if (t) safe(() => document.ariaNotify(t, { priority: prio }));
  }
};
const syncEl = (el) => {
  if (!isEl(el)) return;
  const tag = el.localName;
  if (tag === 'dialog') {
    if (hasA(el, 'data-qed-modal') && el.isConnected) {
      if (!el.matches?.(':modal')) { if (el.open) { closeDlg(el); el.removeAttribute('open'); } safe(() => el.showModal?.()); }
      const cb = el.getAttribute('closedby');
      if ((cb === 'any' || cb === 'none') && !('closedBy' in (globalThis.HTMLDialogElement?.prototype || {})) && !el.__qedLD) {
        el.__qedLD = true; let down = false;
        const out = (e) => { const r = e.target === el && el.getBoundingClientRect?.(); return r && (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom); };
        el.addEventListener('pointerdown', (e) => { down = out(e); });
        el.addEventListener('pointerup', (e) => { if (down && out(e) && el.open && el.getAttribute('closedby') === 'any') el.close?.(); down = false; });
        el.addEventListener('cancel', (e) => { if (el.getAttribute('closedby') === 'none') e.preventDefault(); });
      }
    } else if (!hasA(el, 'data-qed-modal') && el.matches?.(':modal')) closeDlg(el);
  } else if (tag === 'details' && hasA(el, 'name')) ensureDetailsName();
  if (hasA(el, 'popover')) {
    if (hasA(el, 'data-qed-toasts')) syncToasts(el);
    else if (hasA(el, 'data-qed-popover-open')) { if (el.isConnected && el.showPopover) { el.__qedPopOpen = true; setPopover(el, true); } }
    else if (el.__qedPopOpen) { el.__qedPopOpen = false; setPopover(el, false); }
  } else if (el.__qedPopOpen) el.__qedPopOpen = false;
};
const syncTree = (el) => {
  if (!isEl(el) || !el.isConnected) return;
  syncEl(el);
  if (el.firstElementChild) for (const q of el.querySelectorAll?.('dialog[data-qed-modal],details[name],[popover]') || []) syncEl(q);
};

const nthChild = (el, idx) => { let c = el.firstChild; for (let i = 0; i < idx && c; i++) c = c.nextSibling; return c; };
const makeWalker = (path) => {
  const [a, b, c] = path, n = path.length;
  return n === 0 ? (r) => r : n === 1 ? (r) => nthChild(r, a) : n === 2 ? (r) => nthChild(nthChild(r, a), b)
    : n === 3 ? (r) => nthChild(nthChild(nthChild(r, a), b), c)
    : (r) => { let cur = r; for (let i = 0; i < n && cur; i++) cur = nthChild(cur, path[i]); return cur; };
};
const walkOrCreateText = (root, path) => {
  let cur = root; const n = path.length;
  for (let i = 0; i < n - 1 && cur; i++) cur = nthChild(cur, path[i]);
  if (!n || !cur) return cur;
  let t = nthChild(cur, path[n - 1]);
  return t || (cur.appendChild(t = document.createTextNode('')), t);
};

export const applySignalToEl = (el, attr, s) => {
  if (attr === 'value') { if (el.value !== s) el.value = s; }
  else if (attr === 'checked') { const on = (s !== '' && s !== 'false'); if (el.checked !== on) el.checked = on; }
  else if (attr) setAttr(el, attr, s);
  else if (el.textContent !== s) el.textContent = s;
};
const writeSlot = (t, tmpl, j, v) => {
  const k = t ? tmpl.kinds[j] : -1;
  if (k === 0) { if (t.nodeValue !== v) t.nodeValue = v; }
  else if (k === 1) { if (t.className !== v) t.className = v; }
  else if (k === 2) { if (t.value !== v) t.value = v; }
  else if (k === 3) setAttr(t, tmpl.attrNames[j], v, tmpl.attrNSs[j], tmpl.attrLocals[j]);
};
const cloneAndInitRow = (tmpl, vals) => {
  const el = tmpl.proto.cloneNode(true), { n, walkers } = tmpl, slots = new Array(n);
  for (let j = 0; j < n; j++) { const t = slots[j] = walkers[j](el), v = vals[j]; if (v !== '' && t) writeSlot(t, tmpl, j, v); }
  return (el.__qedSlots = slots, el.__qedTmpl = true, el);
};

const fwd = (k) => (...a) => { a.pop(); Q()[k]?.(...a); return okU(); };
const bindSig = (node, name, attr) => {
  const g = Q(), el = g.nodes[node];
  if (el) { g.sig.set(name, { el, attr }); (el.__qedSigs ||= []).push(name); const v = g.sigVals.get(name); if (v !== undefined) applySignalToEl(el, attr, v); }
  return okU();
};
const toNameSet = (xs) => {
  if (!xs) return EMPTY_SET;
  if (xs instanceof Set) return xs;
  if (typeof xs === 'string') return new Set(JSON.parse(xs));
  const s = new Set(); for (let cur = xs; cur?.t === 1; cur = cur.f[1]) s.add(cur.f[0]); return s;
};
const unlink = (p, c) => { dropNode(c); p.removeChild(c); syncToasts(p); };
const insertSync = (p, c, fn) => {
  const f = c.nodeType === 11 || c.localName === '#fragment', kids = p.isConnected && f ? [...c.childNodes] : null;
  fn(); if (f) dropNode(c);
  if (p.isConnected) { if (kids) for (const k of kids) syncTree(k); else syncTree(c); syncToasts(p); }
};
const placeBefore = (p, c, ref) => {
  if (!p || !c || ref === c) return;
  if (c.parentNode === p && p.moveBefore) { try { p.moveBefore(c, ref); return; } catch (_) {} }
  insertSync(p, c, () => p.insertBefore(c, ref));
};
const mutAttr = (node, k, v) => {
  const el = elOf(node); if (!el) return okU();
  if (k === 'open' && el.localName === 'details') el.__qedOpen = v !== null;
  const ns = attrNS(k);
  if (v === null) remAttr(el, k, ns); else setAttr(el, k, v, ns, ns ? attrLocal(k) : k);
  if (SYNC_ATTRS.has(k)) syncEl(el);
  return okU();
};

export const dom = {
  createElement(ns, tag) { const real = ns || (tag === 'svg' ? SVG_NS : ''); return ok(nodeId(real ? document.createElementNS(real, tag) : document.createElement(tag))); },
  childNamespace(n) { const e = elOf(n); return ok(e?.namespaceURI === SVG_NS && e.localName !== 'foreignObject' ? SVG_NS : ''); },
  createText(s) { return ok(nodeId(document.createTextNode(s))); }, createFragment() { return ok(nodeId(document.createDocumentFragment())); },
  setAttribute(n, k, v) { return mutAttr(n, k, v); }, removeAttribute(n, k) { return mutAttr(n, k, null); },
  retainAttributes(n, list) {
    const el = elOf(n); if (!isEl(el)) return okU();
    const prevRaw = managedAttrs.get(el);
    if (!prevRaw) { if (list && (typeof list === 'string' || list.t === 1)) managedAttrs.set(el, list); return okU(); }
    if (prevRaw === list) return okU();
    const prev = toNameSet(prevRaw), names = toNameSet(list);
    let needSync = false;
    for (const k of prev) if (!names.has(k)) {
      if (k === 'value') el.value = '';
      else if (k === 'checked') el.checked = false;
      else if (k === 'open' && el.localName === 'details') el.__qedOpen = false;
      if (SYNC_ATTRS.has(k)) needSync = true;
      remAttr(el, k);
    }
    names.size > 0 ? managedAttrs.set(el, names) : managedAttrs.delete(el);
    if (needSync) syncEl(el);
    return okU();
  },
  getAttribute(n, k) { return ok(elOf(n)?.getAttribute(k) ?? ''); },
  appState() { const s = globalThis.__qedHmrState; if (typeof s === 'string') { delete globalThis.__qedHmrState; return ok(s); } return ok(byId('qed-state')?.textContent ?? ''); },
  clearHandlers(n) { const e = elOf(n), at = e?.attributes; if (at) for (let i = at.length - 1; i >= 0; i--) { const k = at[i].name; if (k.startsWith('data-qed-on')) e.removeAttribute(k); } return okU(); },
  setValue(n, v) { const e = elOf(n); if (e && e.value !== v) e.value = v; return okU(); }, setChecked(n, on) { const e = elOf(n); if (e) e.checked = !!on; return okU(); },
  setText(n, s) { const e = elOf(n); if (e && e.textContent !== s) e.textContent = s; return okU(); },
  today() { const d = new Date(), p = (n) => (n < 10 ? '0' : '') + n; return ok(`${d.getFullYear()}-${p(d.getMonth() + 1)}-${p(d.getDate())}`); },
  currentPath() { return ok(location.pathname + location.search); }, pushPath(p) { history.pushState({}, '', p); return okU(); },
  appendChild(p, c) { const N = Q().nodes, e = N[p], x = N[c]; if (e && x) insertSync(e, x, () => e.appendChild(x)); return okU(); },
  childAt(p, i) { return ok(nodeId(elOf(p)?.childNodes[i] ?? null)); }, childCount(p) { return ok(elOf(p)?.childNodes.length ?? 0); },
  appRoot() { const r = byId('app')?.firstElementChild ?? null; if (r) syncTree(r); return ok(nodeId(r)); }, isConnected(n) { return ok(elOf(n)?.isConnected ? 1 : 0); },
  removeChild(p, i) { const e = elOf(p), o = e?.childNodes[i]; if (o) unlink(e, o); return okU(); },
  replaceChild(p, i, n) { const N = Q().nodes, e = N[p], c = N[n], o = e?.childNodes[i]; if (o && c) { if (o !== c) dropNode(o); insertSync(e, c, () => e.replaceChild(c, o)); } return okU(); },
  insertBefore(p, i, c) { const N = Q().nodes, e = N[p]; if (e) placeBefore(e, N[c], e.childNodes[i] || null); return okU(); },
  insertBeforeRef(p, r, c) { const N = Q().nodes; placeBefore(N[p], N[c], r ? N[r] : null); return okU(); },
  removeNode(p, c) { const N = Q().nodes, e = N[p], x = N[c]; if (e && x && x.parentNode === e) unlink(e, x); return okU(); },
  clearChildren(p) { const e = elOf(p); if (e) { for (let c = e.firstChild; c; c = c.nextSibling) dropNode(c); e.replaceChildren ? e.replaceChildren() : (e.textContent = ''); syncToasts(e); } return okU(); },
  mountRoot(n) { const r = byId('app'), e = elOf(n); if (r && e) { r.replaceChildren(e); syncTree(e); } return okU(); },
  portSend(nm, pl) { Q().ports?.[nm]?.(pl); return okU(); },
  bindSignal(n, nm) { return bindSig(n, nm, null); }, bindSignalAttr: bindSig,
  getSigSlot(nm) { return ok(Q().sigEv.get(nm) || 0); }, setSigSlot(nm, slot) { Q().sigEv.set(nm, slot); return okU(); },
  compileRowTmpl(protoNode, slotPaths, slotAttrs, evPaths, evNames) {
    const g = Q(), proto = g.nodes[protoNode]; if (!proto) return ok(0);
    dropNode(proto);
    const n = slotPaths.length, walkers = slotPaths.map(makeWalker), attrNames = slotAttrs.slice();
    const kinds = Uint8Array.from(attrNames, (a) => a === '' ? 0 : a === 'class' ? 1 : a === 'value' ? 2 : 3);
    const attrNSs = attrNames.map((a, i) => kinds[i] === 3 ? attrNS(a) : null), attrLocals = attrNames.map((a, i) => attrNSs[i] ? attrLocal(a) : a);
    const evWalkers = evPaths.map((p, i) => { const w = makeWalker(p); w(proto)?.setAttribute('data-qed-row-on-' + evNames[i], String(i)); return w; });
    return ok(g.tmpls.push({ proto, n, slotPaths, walkers, kinds, attrNames, attrNSs, attrLocals, evN: evPaths.length, evWalkers, evNames }) - 1);
  },
  mountTmplRow(id, vals) { const t = Q().tmpls[id]; return ok(t ? nodeId(cloneAndInitRow(t, vals)) : 0); },
  mountTmplRows(p, id, rows) {
    const g = Q(), e = g.nodes[p], t = g.tmpls[id], m = rows.length, ids = new Array(m); ids.r = 1;
    if (!e || !t) { ids.fill(0); return ok(ids); }
    const N = g.nodes, F = g.free, frag = document.createDocumentFragment();
    for (let i = 0; i < m; i++) { const el = cloneAndInitRow(t, rows[i]); ids[i] = allocSlot(el, N, F); frag.appendChild(el); }
    e.appendChild(frag); if (e.isConnected) syncToasts(e); return ok(ids);
  },
  patchTmplRow(n, id, nv, ov) { if (ov === nv) return okU(); const g = Q(), el = g.nodes[n], t = g.tmpls[id], s = el?.__qedSlots; if (s && t) for (let j = 0; j < t.n; j++) { const v = nv[j]; if (!ov || ov[j] !== v) writeSlot(s[j], t, j, v); } return okU(); },
  hydrateTmplRow(n, id) {
    const g = Q(), el = g.nodes[n], t = g.tmpls[id]; if (!el || !t) return okU();
    const s = new Array(t.n);
    for (let j = 0; j < t.n; j++) s[j] = t.kinds[j] === 0 ? walkOrCreateText(el, t.slotPaths[j]) : t.walkers[j](el);
    for (let j = 0; j < t.evN; j++) { const c = t.evWalkers[j](el); if (c) { c.removeAttribute('data-qed-on-' + t.evNames[j]); c.setAttribute('data-qed-row-on-' + t.evNames[j], String(j)); } }
    return (el.__qedSlots = s, el.__qedTmpl = true, okU());
  },
  wsOpen(c, u, b) { Q().wsOpen?.(c, u, !!b); return okU(); },
  fetchStream: fwd('fetchStream'), httpSend: fwd('httpSend'), httpSendBytes: fwd('httpSendBytes'), effect: fwd('effect'),
  effectResult: fwd('effectResult'), wsSendBytes: fwd('wsSendBytes'), wsSendText: fwd('wsSendText'), wsClose: fwd('wsClose'),
};
