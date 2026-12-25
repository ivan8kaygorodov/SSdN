from lcgen import *
x,a,b,p,q = [V(s) for s in 'xabpq']
c = m(a,b)-m(b,a)
def id4z(x,a,b,z,t):
    x,a,b,z,t = map(W,(x,a,b,z,t)); c=m(a,b)-m(b,a)
    return (f"lem_id2_X h hδ {lw(x)} {lw(a)} {lw(b)} {lw(z)} {lw(t)}", m(m(m(x,c),t),z), E())
def id5z(x,a,b,z,t):
    x,a,b,z,t = map(W,(x,a,b,z,t)); c=m(a,b)-m(b,a)
    return (f"lem_id2_Y h hδ {lw(x)} {lw(a)} {lw(b)} {lw(z)} {lw(t)}", m(m(x,m(c,t)),z), E())
cy=m(c,p)
hy = [dnov(m(a,b),x,q), dnov(m(b,a),x,q), dnov(m(m(a,b),p),x,q), dnov(m(m(b,a),p),x,q), R(p,dnov(m(a,b),x,q)), R(p,dnov(m(b,a),x,q)),
      id4z(x,a,b,p,q), id5z(x,a,b,p,q), id5z(x,a,b,q,p)]
hy = with_rc(hy, [m(x,m(cy,q))])
print(gen(hy, m(x,m(cy,q)), E()))
