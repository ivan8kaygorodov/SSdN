from lcgen import *
import sys
x,a,b,z,t = [V(s) for s in 'xabzt']
c = m(a,b) - m(b,a)
X = m(m(m(x,c),t),z); Y = m(m(x,m(c,t)),z)
w = m(m(x,t),z)
core = [dnov(a,w,b), dnov(b,w,a), dnov(a,b,w),
  id3(x,a,t,z,b), id3(x,b,t,z,a), L(a,id2(x,b,z,t)), L(b,id2(x,a,z,t)),
  id2(m(b,x),a,z,t), id2(m(a,x),b,z,t), id2(x,a,z,m(b,t)), id2(x,b,z,m(a,t)),
  id3(x,a,b,t,z), id3(x,b,a,t,z), R(z,L(x,dnov(a,b,t))),
  R(z,id1(x,a,b,t)), R(z,id1(x,b,a,t)), id2(x,c,z,t), R(z,R(t,dnov(a,b,x)))]
hy = with_rc(core, [X, Y])
print(len(hy), file=sys.stderr)
which = sys.argv[1]
if which == 'XY1':
    print(gen(hy, Y, (1+d)*X, scale=d*(1+d)))
elif which == 'XY2':
    print(gen(hy, Y, (d-1)*X, scale=d**2*(1+d)))
else:
    print(gen(hy, X, E(), scale=2*d**2*(1+d)**2))
