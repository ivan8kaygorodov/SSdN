"""Find linear_combination certificates for multilinear identities of delta-Novikov algebras.
Usage: python idcert.py  (edit TARGETS)
Words: variables are strings, products are tuples (a,b).
"""
import itertools, sympy as sp
d = sp.Symbol('d')

def mul(a,b): return (a,b)

def D(a,b,c):  # d(ab)c - a(bc) - d(ba)c + b(ac)
    return {((a,b),c): d, (a,(b,c)): -1, ((b,a),c): -d, (b,(a,c)): 1}
def C(a,b,c):  # (ab)c - (ac)b
    return {((a,b),c): 1, ((a,c),b): -1}

def add(acc, poly, coef):
    for k,v in poly.items():
        acc[k] = acc.get(k,0) + coef*v

def lean(w):
    if isinstance(w,str): return w
    return f"μ ({lean(w[0])}) ({lean(w[1])})"

def gens(vars_):
    """degree-(n) consequences for n = len(vars_) = 4"""
    out = []
    n = len(vars_)
    # substitution: one slot is a product of two variables
    for perm in itertools.permutations(vars_):
        a,b,c,e = perm
        for name,F,ln in (('D',D,'h.1'),('C',C,'h.2')):
            for slot in range(3):
                args = [a,b,c]; sub=[a,b,c]
                pair = (args[slot], e)
                if slot==0: A=(pair,b,c)
                elif slot==1: A=(a,pair,c)
                else: A=(a,b,pair)
                out.append((F(*A), f"{ln} ({lean(A[0])}) ({lean(A[1])}) ({lean(A[2])})"))
            # right / left multiplication by e
            p = F(a,b,c)
            out.append(({(k,e):v for k,v in p.items()}, f"LinearMap.congr_fun (congrArg μ ({ln} {a} {b} {c})) {e}"))
            out.append(({(e,k):v for k,v in p.items()}, f"congrArg (μ {e}) ({ln} {a} {b} {c})"))
    # dedupe by term string
    seen=set(); res=[]
    for p,s in out:
        if s not in seen: seen.add(s); res.append((p,s))
    return res

def certify(target, vars_, extra_sub=None):
    G = gens(vars_)
    monos = sorted({m for p,_ in G for m in p} | set(target), key=str)
    idx = {m:i for i,m in enumerate(monos)}
    M = sp.zeros(len(monos), len(G))
    for j,(p,_) in enumerate(G):
        for m,v in p.items(): M[idx[m],j] += v
    b = sp.zeros(len(monos),1)
    for m,v in target.items(): b[idx[m]] = v
    sol = None
    try:
        sol, params = M.gauss_jordan_solve(b)
    except ValueError:
        return None
    sol = sol.subs({p:0 for p in params})
    terms=[]
    for j,(p,s) in enumerate(G):
        c = sp.simplify(sol[j])
        if c != 0: terms.append((c,s))
    return terms

if __name__ == "__main__":
    # id1: (x(yt))z - (x(yz))t = 0
    tgt = {(('x',('y','t')),'z'):1, (('x',('y','z')),'t'):-1}
    r = certify(tgt, ['x','y','z','t'])
    print(r)

def to_lean(terms, scale):
    parts=[]
    for c,s in terms:
        c2 = sp.factor(sp.simplify(c*scale))
        cs = str(c2).replace('**','^').replace('d','δ')
        parts.append(f"({cs} : K) • ({s})")
    return " + ".join(parts)

def emit(target, scale):
    r = certify(target, ['x','y','z','t'])
    return to_lean(r, scale) if r else None

def emit_haves(target, scale, vars_=('x','y','z','t')):
    r = certify(target, list(vars_))
    if r is None: return None
    haves=[]; parts=[]
    for i,(c,s) in enumerate(r):
        c2 = sp.factor(sp.simplify(c*scale))
        cs = str(c2).replace('**','^').replace('d','δ')
        haves.append(f"  have e{i} := {s}\n  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e{i}")
        parts.append(f"({cs} : K) • e{i}")
    return "\n".join(haves), " + ".join(parts)
