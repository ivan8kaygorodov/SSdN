from lcgen import *
import subprocess
x,a,b,z,t,y,s = [V(q) for q in 'xabztys']
c = m(a,b) - m(b,a)
X = m(m(m(x,c),t),z); Y = m(m(x,m(c,t)),z)
w = m(m(x,t),z)
# id3
xs = m(x,s); yt=m(y,t)
h3 = [id2(xs,y,z,t), R(z,R(t,dnov(y,x,s))), R(z,rc(x,s,yt)), R(z,id1(x,y,s,t)), R(z,R(t,rc(x,s,y)))]
p3 = gen(h3, m(y,m(m(m(x,s),t),z)), d**3*m(m(m(m(y,x),s),t),z) + (1+d+d**2)*(m(m(m(x,m(y,s)),t),z) - d*m(m(m(m(x,y),s),t),z)))
core = [dnov(a,w,b), dnov(b,w,a), dnov(a,b,w),
  id3(x,a,t,z,b), id3(x,b,t,z,a), L(a,id2(x,b,z,t)), L(b,id2(x,a,z,t)),
  id2(m(b,x),a,z,t), id2(m(a,x),b,z,t), id2(x,a,z,m(b,t)), id2(x,b,z,m(a,t)),
  id3(x,a,b,t,z), id3(x,b,a,t,z), R(z,L(x,dnov(a,b,t))),
  R(z,id1(x,a,b,t)), R(z,id1(x,b,a,t)), id2(x,c,z,t), R(z,R(t,dnov(a,b,x)))]
hy = with_rc(core, [X, Y])
pX = gen(hy, X, E(), scale=2*d**2*(1+d)**2)
pY = gen(hy, Y, (1+d)*X, scale=d*(1+d))
src = f'''import DNov.Identities

/-!
# §5: `lem:id1` (eq:id3) and `lem:id2`

Certificates found by `scripts/mk_id2.py` (small linear systems over `ℚ(δ)` built from the instances
used in the paper's proof, plus right-commutativity normalisation).
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace DNov

variable {{K V : Type*}} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {{δ : K}} {{μ : Mult K V}}

/-- `lem:id1` (eq:id3) applied to `x`:
`y(((xs)t)z) = δ³(((yx)s)t)z + [3]( ((x(ys))t)z − δ(((xy)s)t)z )` -/
theorem lem_id1_id3 (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x y s t z : V) :
    μ y (μ (μ (μ x s) t) z) = δ ^ 3 • μ (μ (μ (μ y x) s) t) z +
      (1 + δ + δ ^ 2) • (μ (μ (μ x (μ y s)) t) z - δ • μ (μ (μ (μ x y) s) t) z) := by
{p3}

/-- `X = ((x[a,b])t)z`, scaled form of (eq:id4) -/
lemma id2_X_scaled (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x a b z t : V) :
    (2 * δ ^ 2 * (1 + δ) ^ 2 : K) • μ (μ (μ x (μ a b - μ b a)) t) z = 0 := by
  simp only [map_sub, LinearMap.sub_apply, smul_sub]
{pX}

/-- `(eq:XY1)` scaled: `δ(1+δ)(Y − (1+δ)X) = 0` -/
lemma id2_Y_scaled (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x a b z t : V) :
    (δ * (1 + δ) : K) • (μ (μ x (μ (μ a b - μ b a) t)) z - (1 + δ) • μ (μ (μ x (μ a b - μ b a)) t) z) = 0 := by
  simp only [map_sub, LinearMap.sub_apply, smul_sub]
{pY}

end DNov
'''
open('../DNov/Identities2.lean','w',encoding='utf-8').write(src)
