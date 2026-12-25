"""Super version of lcgen: homogeneous letters with parities, exact Koszul signs.

Global P: letter -> parity (0/1) for the current case.
Lean context: `hS : IsDNovSuper δ G`, membership hyps named `h<letter>`.
"""
import itertools
import sympy as sp
from lc import E, d, lean_word, lean_coef, Problem

P = {}


def V(s): return E.v(s)
def m(a, b): return a * b


def parse(s):
    def q(s, i):
        if s[i] == '(':
            l, i = q(s, i + 1); assert s[i] == '*'
            r, i = q(s, i + 1); assert s[i] == ')'
            return ('m', l, r), i + 1
        j = i
        while j < len(s) and s[j] not in '*()': j += 1
        return s[i:j], j
    return q(s, 0)[0]


def ts(t): return t if isinstance(t, str) else '(' + ts(t[1]) + '*' + ts(t[2]) + ')'
def letters(t): return [t] if isinstance(t, str) else letters(t[1]) + letters(t[2])
def par_t(t): return sum(P[c] for c in letters(t)) % 2
def word_of(e):
    assert len(e.t) == 1 and list(e.t.values())[0] == 1, e.t
    return list(e.t.keys())[0]
def par(e): return par_t(parse(word_of(e)))
def mem_t(t):
    if isinstance(t, str): return f"h{t}"
    return f"(mm {par_t(t)} (by decide) {mem_t(t[1])} {mem_t(t[2])})"
def mem(e): return mem_t(parse(word_of(e)))
def lw(e): return lean_word(word_of(e))
def s(i, j): return -1 if (i == 1 and j == 1) else 1


SIMPS = "simp only [map_sub, map_smul, map_add, map_neg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, sgn00, sgn01, sgn10, sgn11, one_smul, neg_smul] at"


def sdnov(x, y, z):
    i, j, k = par(x), par(y), par(z)
    return (f"hS.1 {i} {j} {k} _ _ _ {mem(x)} {mem(y)} {mem(z)}",
            d*m(m(x, y), z) - m(x, m(y, z)), s(i, j)*(d*m(m(y, x), z) - m(y, m(x, z))))


def src(x, y, z):
    i, j, k = par(x), par(y), par(z)
    return (f"hS.2 {i} {j} {k} _ _ _ {mem(x)} {mem(y)} {mem(z)}", m(m(x, y), z), s(j, k)*m(m(x, z), y))


def R(w, h):
    lean, l, r = h
    return (f"LinearMap.congr_fun (congrArg μ ({lean})) {lw(w)}", m(l, w), m(r, w))


def L(w, h):
    lean, l, r = h
    return (f"congrArg (μ {lw(w)}) ({lean})", m(w, l), m(w, r))


# ---------- superization of a multilinear identity relative to a reference letter order ----------
def ksign(word, ref):
    lt = letters(parse(word))
    pos = {c: i for i, c in enumerate(ref)}
    sg = 1
    for a in range(len(lt)):
        for b in range(a + 1, len(lt)):
            u, v = lt[a], lt[b]
            if pos[u] > pos[v] and P[u] == 1 and P[v] == 1:
                sg = -sg
    return sg


def superize(e, ref):
    return E({w: c * ksign(w, ref) for w, c in e.t.items()})


def ksign_lean(word, ref, pn):
    """Lean product of sgn factors for the Koszul sign of `word` rel. `ref`; pn: letter -> lean parity name"""
    lt = letters(parse(word))
    pos = {c: i for i, c in enumerate(ref)}
    fs = []
    for a in range(len(lt)):
        for b in range(a + 1, len(lt)):
            u, v = lt[a], lt[b]
            if pos[u] > pos[v]:
                fs.append(f"sgn (K := K) {pn[v]} {pn[u]}")
    return fs


# ---------- super lemma templates (generic statements generated from plain identities) ----------
class SLemma:
    """A super identity  lhs = rhs  (plain E in formal letters), reference order `ref`.
    name: Lean name; extra: extra leading args (e.g. 'hS hδ1')."""

    def __init__(self, name, formals, lhs, rhs, extra, ref):
        self.name, self.formals, self.lhs, self.rhs, self.extra, self.ref = name, formals, lhs, rhs, extra, ref

    def inst(self, *args):
        """instance at element args (E words); returns exact (lean, lhs, rhs)"""
        sub = dict(zip(self.formals, args))
        old = dict(P)
        # formal parities = parities of args
        for f, a in sub.items():
            P['#' + f] = par(a)

        def ev(e):
            out = E()
            for w, c in e.t.items():
                # Koszul sign with formal parities
                lt = letters(parse(w))
                pos = {f: i for i, f in enumerate(self.ref)}
                sg = 1
                for a in range(len(lt)):
                    for b in range(a + 1, len(lt)):
                        u, v = lt[a], lt[b]
                        if pos[u] > pos[v] and P['#' + u] == 1 and P['#' + v] == 1:
                            sg = -sg
                out = out + (c * sg) * subst(parse(w), sub)
            return out
        l, r = ev(self.lhs), ev(self.rhs)
        P.clear(); P.update(old)
        pars = " ".join(str(par(a)) for a in args)
        mems = " ".join(mem(a) for a in args)
        return (f"{self.name} {self.extra} {pars} {mems}", l, r)


def subst(t, sub):
    if isinstance(t, str): return sub[t]
    return m(subst(t[1], sub), subst(t[2], sub))


# ---------- rc canonicalisation (super) ----------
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
    if isinstance(t, str): return t
    h, args = spine(t); args = list(args); k = len(args)
    for i in range(k):
        pre = build(h, args[:i]); rest = tuple(args[i+1:])
        def wi(hyp, pre=pre, rest=rest):
            hyp = L(tE(pre), hyp)
            for r in rest: hyp = R(tE(r), hyp)
            return wrap(hyp)
        args[i] = canon_hyps(args[i], wi, out)
    changed = True
    while changed:
        changed = False
        for j in range(k - 1):
            if ts(args[j]) > ts(args[j+1]):
                pre = build(h, args[:j]); rest = args[j+2:]
                hyp = src(tE(pre), tE(args[j]), tE(args[j+1]))
                for r in rest: hyp = R(tE(r), hyp)
                out.append(wrap(hyp))
                args[j], args[j+1] = args[j+1], args[j]
                changed = True
    return build(h, args)


def with_rc(hyps, extra_E=()):
    words = set()
    for (_, l, r) in hyps: words |= set(l.t) | set(r.t)
    for e in extra_E: words |= set(e.t)
    out = []
    for w in sorted(words): canon_hyps(parse(w), lambda x: x, out)
    seen = set(); res = list(hyps)
    for hy in out:
        if hy[0] not in seen:
            seen.add(hy[0]); res.append(hy)
    return res


def gen(hyps, tl, tr, scale=1, prefix="e"):
    Pb = Problem()
    for (lean, l, r) in hyps: Pb.add(lean, l, r)
    sol = Pb.solve(tl, tr, scale)
    if sol is None: return None
    lines, terms = [], []
    for j, (i, v) in enumerate(sol):
        lines.append(f"  have {prefix}{j} := {Pb.hyps[i][0]}")
        lines.append(f"  try {SIMPS} {prefix}{j}")
        terms.append(f"{lean_coef(v)} • {prefix}{j}")
    if not terms:
        lines.append("  module")
    else:
        lines.append("  linear_combination (norm := module) " + " + ".join(terms))
    return "\n".join(lines)
