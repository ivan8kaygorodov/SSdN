from lcgen import *
x,y,s,t,z = map(V,'xystz'.replace('ys','ys'))  # names
x,y,s,t,z = V('x'),V('y'),V('s'),V('t'),V('z')
xs = m(x,s); yt=m(y,t); ys=m(y,s)
hy = [id2(xs,y,z,t), R(z,R(t,dnov(y,x,s))), R(z,rc(x,s,yt)), R(z,id1(x,y,s,t)), R(z,R(t,rc(x,s,y)))]
tl, tr = m(y,m(m(m(x,s),t),z)), d**3*m(m(m(m(y,x),s),t),z) + (1+d+d**2)*(m(m(m(x,m(y,s)),t),z) - d*m(m(m(m(x,y),s),t),z))
print(gen(hy, tl, tr))
