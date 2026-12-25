"""Small coefficient finder for `linear_combination (norm := module)`.

Elements of the free nonassociative algebra are dicts word -> sympy coefficient (in d = delta).
Hypotheses are instances of templates; we solve  target = sum c_i (lhs_i - rhs_i)  over Q(d).
Usage: build a Problem, add hypotheses, call solve(); prints Lean code.
"""
import sympy as sp

d = sp.Symbol('d')


class E:
    def __init__(self, terms=None):
        self.t = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def v(name):
        return E({name: sp.Integer(1)})

    def __add__(self, o):
        r = dict(self.t)
        for k, v in o.t.items():
            r[k] = sp.expand(r.get(k, 0) + v)
        return E(r)

    def __neg__(self):
        return E({k: -v for k, v in self.t.items()})

    def __sub__(self, o):
        return self + (-o)

    def __rmul__(self, c):
        return E({k: sp.expand(c * v) for k, v in self.t.items()})

    def __mul__(self, o):  # algebra product
        r = {}
        for k1, v1 in self.t.items():
            for k2, v2 in o.t.items():
                k = '(' + k1 + '*' + k2 + ')'
                r[k] = sp.expand(r.get(k, 0) + v1 * v2)
        return E(r)


def lean_word(w):
    """render a word like ((x*a)*b) as Lean `μ (μ x a) b`"""
    def parse(s, i):
        if s[i] == '(':
            l, i = parse(s, i + 1)
            assert s[i] == '*'
            r, i = parse(s, i + 1)
            assert s[i] == ')'
            return ('m', l, r), i + 1
        j = i
        while j < len(s) and s[j] not in '*()':
            j += 1
        return s[i:j], j
    t, _ = parse(w, 0)

    def out(t):
        if isinstance(t, str):
            return t
        return f"(μ {out(t[1])} {out(t[2])})"
    return out(t)


def lean_coef(c):
    s = str(sp.factor(c)).replace('**', '^').replace('d', 'δ')
    return f"({s} : K)"


class Problem:
    def __init__(self):
        self.hyps = []  # (lean_term, E lhs-rhs)

    def add(self, lean, lhs, rhs):
        self.hyps.append((lean, lhs - rhs))

    def solve(self, target_lhs, target_rhs, scale=1):
        tgt = scale * (target_lhs - target_rhs)
        cs = sp.symbols(f'c0:{len(self.hyps)}')
        tot = E()
        for c, (_, e) in zip(cs, self.hyps):
            tot = tot + c * e
        diff = tgt - tot
        eqs = list(diff.t.values())
        sol = sp.solve(eqs, cs, dict=True)
        if not sol:
            print("NO SOLUTION")
            return None
        s = sol[0]
        out = []
        for i, (c, (lean, _)) in enumerate(zip(cs, self.hyps)):
            v = sp.simplify(s.get(c, c).subs({cc: 0 for cc in cs}))
            if v != 0:
                out.append((i, v))
        return out
