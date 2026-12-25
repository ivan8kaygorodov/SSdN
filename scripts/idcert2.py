"""General-degree certificate finder for delta-Novikov identities (multilinear)."""
import itertools, functools, sympy as sp
d = sp.Symbol('d')

def lean(w):
    return w if isinstance(w,str) else f"μ ({lean(w[0])}) ({lean(w[1])})"

@functools.lru_cache(None)
def words(S):
    S = tuple(sorted(S))
    if len(S)==1: return (S[0],)
    res=[]
    items=list(S)
    for r in range(1,len(items)):
        for A in itertools.combinations(items,r):
            B=tuple(x for x in items if x not in A)
            for wa in words(A):
                for wb in words(B):
                    res.append((wa,wb))
    return tuple(res)

def D(a,b,c): return {((a,b),c): d, (a,(b,c)): -1, ((b,a),c): -d, (b,(a,c)): 1}
def C(a,b,c): return {((a,b),c): 1, ((a,c),b): -1}

def parts3(S):
    S=list(S)
    for assign in itertools.product(range(3), repeat=len(S)):
        if len(set(assign))==3:
            yield tuple(tuple(x for x,a in zip(S,assign) if a==k) for k in range(3))

@functools.lru_cache(None)
def cons(S):
    S=tuple(sorted(S)); out={}
    for A,B,Cc in parts3(S):
        for wa in words(A):
            for wb in words(B):
                for wc in words(Cc):
                    for F,ln in ((D,'h.1'),(C,'h.2')):
                        out[f"{ln} ({lean(wa)}) ({lean(wb)}) ({lean(wc)})"]=F(wa,wb,wc)
    items=list(S)
    for r in range(3,len(items)):
        for S1 in itertools.combinations(items,r):
            S2=tuple(x for x in items if x not in S1)
            for s,q in cons(S1):
                for w in words(S2):
                    out[f"LinearMap.congr_fun (congrArg μ ({s})) ({lean(w)})"]={(k,w):v for k,v in q.items()}
                    out[f"congrArg (μ ({lean(w)})) ({s})"]={(w,k):v for k,v in q.items()}
    return tuple(out.items())

def certify(target, vars_):
    G = cons(tuple(sorted(vars_)))
    monos = sorted({m for _,p in G for m in p} | set(target), key=str)
    idx = {m:i for i,m in enumerate(monos)}
    M = sp.zeros(len(monos), len(G))
    for j,(_,p) in enumerate(G):
        for m,v in p.items(): M[idx[m],j] += v
    b = sp.zeros(len(monos),1)
    for m,v in target.items(): b[idx[m]] += v
    try:
        sol, params = M.gauss_jordan_solve(b)
    except ValueError:
        return None
    sol = sol.subs({p:0 for p in params})
    return [(sp.simplify(sol[j]), s) for j,(s,_) in enumerate(G) if sp.simplify(sol[j]) != 0]

def emit_haves(target, vars_, scale=1):
    r = certify(target, vars_)
    if r is None: return None
    hv=[]; parts=[]
    for i,(c,s) in enumerate(r):
        c2 = sp.factor(sp.simplify(c*scale))
        cs = str(c2).replace('**','^').replace('d','δ')
        hv.append(f"  have e{i} := {s}\n  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e{i}")
        parts.append(f"({cs} : K) • e{i}")
    return "\n".join(hv), " + ".join(parts), r

def certify_spec(target, vars_, dval):
    G = cons(tuple(sorted(vars_)))
    monos = sorted({m for _,p in G for m in p} | set(target), key=str)
    idx = {m:i for i,m in enumerate(monos)}
    M = sp.zeros(len(monos), len(G))
    for j,(_,p) in enumerate(G):
        for m,v in p.items(): M[idx[m],j] += sp.sympify(v).subs(d,dval)
    b = sp.zeros(len(monos),1)
    for m,v in target.items(): b[idx[m]] += sp.sympify(v).subs(d,dval)
    try:
        sol, params = M.gauss_jordan_solve(b)
    except ValueError:
        return None
    sol = sol.subs({p:0 for p in params})
    return [(sol[j], s) for j,(s,_) in enumerate(G) if sol[j] != 0]
