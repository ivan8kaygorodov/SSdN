"""Templates of DNov identities for lc.py, and Lean generation."""
from lc import E, d, lean_word, lean_coef, Problem
import sympy as sp

V = E.v
def m(a, b): return a * b

def W(s):  # word string -> E ; accepts names or E
    return s if isinstance(s, E) else V(s)

def lw(e):  # E with single word -> lean
    (k,) = e.t.keys(); return lean_word(k)

# templates: name -> (lean fn name with args, lhs, rhs)
def dnov(x, y, z):
    x, y, z = map(W, (x, y, z))
    return (f"h.1 {lw(x)} {lw(y)} {lw(z)}", d*m(m(x,y),z) - m(x,m(y,z)), d*m(m(y,x),z) - m(y,m(x,z)))
def rc(x, y, z):
    x, y, z = map(W, (x, y, z))
    return (f"h.2 {lw(x)} {lw(y)} {lw(z)}", m(m(x,y),z), m(m(x,z),y))
def id1(x, y, z, t):
    x, y, z, t = map(W, (x, y, z, t))
    return (f"lem_id1_elem h hδ1 {lw(x)} {lw(y)} {lw(z)} {lw(t)}", m(m(x,m(y,t)),z), m(m(x,m(y,z)),t))
def id2(x, y, z, t):
    x, y, z, t = map(W, (x, y, z, t))
    return (f"lem_id1_id2 h hδ1 {lw(x)} {lw(y)} {lw(z)} {lw(t)}", m(y,m(m(x,t),z)),
            d**2*m(m(m(y,x),t),z) + (1+d)*(m(m(x,m(y,t)),z) - d*m(m(m(x,y),t),z)))
def id3(x, y, s, t, z):
    x, y, s, t, z = map(W, (x, y, s, t, z))
    return (f"lem_id1_id3 h hδ1 {lw(x)} {lw(y)} {lw(s)} {lw(t)} {lw(z)}", m(y,m(m(m(x,s),t),z)),
            d**3*m(m(m(m(y,x),s),t),z) + (1+d+d**2)*(m(m(m(x,m(y,s)),t),z) - d*m(m(m(m(x,y),s),t),z)))

def R(w, h):
    w = W(w); lean, l, r = h
    return (f"LinearMap.congr_fun (congrArg μ ({lean})) {lw(w)}", m(l, w), m(r, w))
def L(w, h):
    w = W(w); lean, l, r = h
    return (f"congrArg (μ {lw(w)}) ({lean})", m(w, l), m(w, r))

SIMP = "simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at"

def gen(hyps, tl, tr, scale=1, prefix="e"):
    P = Problem()
    for (lean, l, r) in hyps:
        P.add(lean, l, r)
    sol = P.solve(tl, tr, scale)
    if sol is None:
        return None
    lines = []
    terms = []
    for j, (i, v) in enumerate(sol):
        lines.append(f"  have {prefix}{j} := {P.hyps[i][0]}")
        lines.append(f"  try {SIMP} {prefix}{j}")
        terms.append(f"{lean_coef(v)} • {prefix}{j}")
    lines.append("  linear_combination (norm := module) " + " + ".join(terms))
    return "\n".join(lines)

# ---------- general E rendering and rc-canonicalization ----------
def lw(e):
    if len(e.t) == 1 and list(e.t.values())[0] == 1:
        (k,) = e.t.keys(); return lean_word(k)
    parts = []
    for k, v in e.t.items():
        parts.append(f"{lean_coef(v)} • {lean_word(k)}")
    return "(" + " + ".join(parts) + ")"

def parse(s):
    def p(s, i):
        if s[i] == '(':
            l, i = p(s, i + 1); r, i = p(s, i + 1); return ('m', l, r), i + 1
        j = i
        while j < len(s) and s[j] not in '*()': j += 1
        return s[i:j], (j + 1 if j < len(s) and s[j] == '*' else j)
    # simple tokenizer: words like ((x*a)*b)
    def q(s, i):
        if s[i] == '(':
            l, i = q(s, i + 1)
            assert s[i] == '*'
            r, i = q(s, i + 1)
            assert s[i] == ')'
            return ('m', l, r), i + 1
        j = i
        while j < len(s) and s[j] not in '*()': j += 1
        return s[i:j], j
    return q(s, 0)[0]

def ts(t):
    return t if isinstance(t, str) else '(' + ts(t[1]) + '*' + ts(t[2]) + ')'
def tE(t): return V(ts(t))
def spine(t):
    args = []
    while not isinstance(t, str):
        args.append(t[2]); t = t[1]
    return t, args[::-1]
def build(h, args):
    for a in args: h = ('m', h, a)
    return h

def canon_hyps(t, wrap, out):
    """returns canonical tree, appends rc hypotheses (wrapped) to out"""
    if isinstance(t, str): return t
    h, args = spine(t)
    args = list(args)
    k = len(args)
    for i in range(k):
        pre = build(h, args[:i])
        rest = args[i+1:]
        def wi(hyp, pre=pre, rest=tuple(rest)):
            hyp = L(tE(pre), hyp)
            for r in rest: hyp = R(tE(r), hyp)
            return wrap(hyp)
        args[i] = canon_hyps(args[i], wi, out)
    # bubble sort
    changed = True
    while changed:
        changed = False
        for j in range(k - 1):
            if ts(args[j]) > ts(args[j+1]):
                pre = build(h, args[:j]); rest = args[j+2:]
                hyp = rc(tE(pre), tE(args[j]), tE(args[j+1]))
                for r in rest: hyp = R(tE(r), hyp)
                out.append(wrap(hyp))
                args[j], args[j+1] = args[j+1], args[j]
                changed = True
    return build(h, args)

def with_rc(hyps, extra_E=()):
    words = set()
    for (_, l, r) in hyps:
        words |= set(l.t) | set(r.t)
    for e in extra_E: words |= set(e.t)
    out = []
    for w in words:
        canon_hyps(parse(w), lambda x: x, out)
    seen = set(); res = list(hyps)
    for hy in out:
        if hy[0] not in seen:
            seen.add(hy[0]); res.append(hy)
    return res
