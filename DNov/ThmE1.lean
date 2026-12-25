import DNov.SIdentities_6

/-!
# §5: Theorem `thm:E`, the case `δ ∉ {0, 1, −1}`

A simple `δ`-Novikov superalgebra (of arbitrary dimension) with `δ ∉ {0,1,−1}` has `𝔄₁ = 0` and is
commutative and associative. The proof follows the paper; instead of (eq:id6) by induction on `k`
we use that `u(xy) − δ(ux)y = 0` for all left-normed `u = (⋯(c y₁)⋯)y_k`, `k ≥ 1`
(`push_zero`), which follows from the super versions of (eq:id4) and (eq:id5).
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}
  {G : Grading μ}

/-! ## signs -/

omit [CharZero K] in
lemma sgn_add_right (i j k : ZMod 2) : sgn (K := K) i (j + k) = sgn i j * sgn i k := by
  rcases Grading.part_cases i with rfl | rfl <;> rcases Grading.part_cases j with rfl | rfl <;>
    rcases Grading.part_cases k with rfl | rfl <;> simp [sgn]

omit [CharZero K] in
lemma sgn_add_left (i j k : ZMod 2) : sgn (K := K) (i + j) k = sgn i k * sgn j k := by
  rw [sgn_comm, sgn_add_right, sgn_comm k, sgn_comm k]

omit [CharZero K] in
lemma sgn_ne_zero (i j : ZMod 2) : sgn (K := K) i j ≠ 0 := by
  unfold sgn; split_ifs <;> simp

omit [CharZero K] in
lemma sgn_mul_self (i j : ZMod 2) : sgn (K := K) i j * sgn i j = 1 := by
  rcases Grading.part_cases i with rfl | rfl <;> rcases Grading.part_cases j with rfl | rfl <;>
    simp [sgn]

/-- the supercommutator `[a,b] = ab − (−1)^{|a||b|} ba` -/
def scom (μ : Mult K V) (pa pb : ZMod 2) (a b : V) : V := μ a b - sgn (K := K) pa pb • μ b a

omit [CharZero K] in
lemma scom_mem {pa pb : ZMod 2} {a b : V} (ha : a ∈ G.part pa) (hb : b ∈ G.part pb) :
    scom μ pa pb a b ∈ G.part (pa + pb) := by
  refine Submodule.sub_mem _ (G.mul_mem _ _ _ _ ha hb) (Submodule.smul_mem _ _ ?_)
  rw [add_comm]; exact G.mul_mem _ _ _ _ hb ha

section notin

variable (hS : IsDNovSuper δ G) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1)
include hS hδ

lemma hne_1 : (δ - 1 : K) ≠ 0 := sub_ne_zero.2 hδ.2.1
lemma hne_2 : ((δ - 1) * (δ + 1) : K) ≠ 0 :=
  mul_ne_zero (sub_ne_zero.2 hδ.2.1) fun h => hδ.2.2 (by linear_combination h)
lemma hne_X : (2 * δ ^ 2 * (δ + 1) ^ 2 : K) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hδ.1))
    (pow_ne_zero _ fun h => hδ.2.2 (by linear_combination h))
lemma hne_Y : (δ * (δ + 1) : K) ≠ 0 :=
  mul_ne_zero hδ.1 fun h => hδ.2.2 (by linear_combination h)

/-- super (eq:id4): `((x[a,b])t)z = 0` for homogeneous elements -/
theorem slem_X {px pa pb pz pt : ZMod 2} {x a b z t : V} (hx : x ∈ G.part px) (ha : a ∈ G.part pa)
    (hb : b ∈ G.part pb) (hz : z ∈ G.part pz) (ht : t ∈ G.part pt) :
    μ (μ (μ x (scom μ pa pb a b)) t) z = 0 := by
  have e := sX hS (hne_1 hS hδ) (hne_2 hS hδ) (hne_X hS hδ) px pa pb pz pt hx ha hb hz ht
  simp only [scom, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  linear_combination (norm := module) e

/-- super (eq:id5): `(x([a,b]t))z = 0` for homogeneous elements -/
theorem slem_Y {px pa pb pz pt : ZMod 2} {x a b z t : V} (hx : x ∈ G.part px) (ha : a ∈ G.part pa)
    (hb : b ∈ G.part pb) (hz : z ∈ G.part pz) (ht : t ∈ G.part pt) :
    μ (μ x (μ (scom μ pa pb a b) t)) z = 0 := by
  have e := sY hS (hne_1 hS hδ) (hne_2 hS hδ) (hne_Y hS hδ) px pa pb pz pt hx ha hb hz ht
  have e2 := slem_X hS hδ hx ha hb hz ht
  simp only [scom, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e2 ⊢
  linear_combination (norm := module) e + (δ + 1 : K) • e2

/-- super (eq:id4) in the form of the paper: `((xz)t)[a,b] = 0` -/
theorem slem_id4 {px pa pb pz pt : ZMod 2} {x a b z t : V} (hx : x ∈ G.part px) (ha : a ∈ G.part pa)
    (hb : b ∈ G.part pb) (hz : z ∈ G.part pz) (ht : t ∈ G.part pt) :
    μ (μ (μ x z) t) (scom μ pa pb a b) = 0 := by
  have hc := scom_mem (μ := μ) ha hb
  rw [hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hx hz) ht hc, hS.2 _ _ _ _ _ _ hx hz hc, map_smul,
    LinearMap.smul_apply, slem_X hS hδ hx ha hb ht hz, smul_zero, smul_zero]

end notin

/-! ## left-normed products of supercommutators -/

/-- `SC n i u`: `u = (⋯([a,b]y₁)⋯)y_n` with homogeneous `a, b, y_j`, `u` of parity `i` -/
inductive SC (G : Grading μ) : ℕ → ZMod 2 → V → Prop
  | base {pa pb : ZMod 2} {a b : V} : a ∈ G.part pa → b ∈ G.part pb →
      SC G 0 (pa + pb) (scom μ pa pb a b)
  | step {n : ℕ} {i j : ZMod 2} {u y : V} : SC G n i u → y ∈ G.part j → SC G (n + 1) (i + j) (μ u y)

omit [CharZero K] in
lemma SC.mem {n : ℕ} {i : ZMod 2} {u : V} (h : SC G n i u) : u ∈ G.part i := by
  induction h with
  | base ha hb => exact scom_mem ha hb
  | step _ hy ih => exact G.mul_mem _ _ _ _ ih hy

section notin2

variable (hS : IsDNovSuper δ G) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1)
include hS hδ

/-- `u(xy) − δ(ux)y = 0` for `u = (⋯([a,b]y₁)⋯)y_n`, `n ≥ 1`, and homogeneous `x, y` -/
lemma push_zero {n : ℕ} {i : ZMod 2} {u : V} (hu : SC G (n + 1) i u) {px py : ZMod 2} {x y : V}
    (hx : x ∈ G.part px) (hy : y ∈ G.part py) : μ u (μ x y) - δ • μ (μ u x) y = 0 := by
  induction n generalizing i u with
  | zero =>
    obtain _ | ⟨hc, hy1⟩ := hu
    rename_i j c y1
    obtain _ | _ := hc
    rename_i pa pb a b ha hb
    have hcm := scom_mem (μ := μ) ha hb
    -- `(c y₁)w = ±(cw)y₁`
    have e1 := hS.2 _ _ _ _ _ _ hcm hy1 (G.mul_mem _ _ _ _ hx hy)
    have e2 := hS.2 _ _ _ _ _ _ hcm hy1 hx
    have e3 := hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hcm hx) hy1 hy
    have e4 := hS.1 _ _ _ _ _ _ hcm hx hy
    have hY := slem_Y hS hδ hx ha hb hy1 hy
    have hX := slem_X hS hδ hx ha hb hy1 hy
    rw [e1, e2, map_smul, LinearMap.smul_apply, e3, smul_smul]
    -- `c(xy) − δ(cx)y = ±(x(cy) − δ(xc)y)`
    have e5 : μ (scom μ pa pb a b) (μ x y) - δ • μ (μ (scom μ pa pb a b) x) y =
        sgn (K := K) (pa + pb) px • (μ x (μ (scom μ pa pb a b) y) - δ • μ (μ x (scom μ pa pb a b)) y) := by
      linear_combination (norm := module) -e4
    have e6 : μ (μ (scom μ pa pb a b) (μ x y) - δ • μ (μ (scom μ pa pb a b) x) y) y1 = 0 := by
      rw [e5, map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, map_smul,
        LinearMap.smul_apply, hY, hX, smul_zero, sub_zero, smul_zero]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e6
    rw [sgn_add_right]
    linear_combination (norm := module) (sgn (K := K) j px * sgn (K := K) j py) • e6
  | succ n ih =>
    obtain _ | ⟨hu', hy1⟩ := hu
    rename_i j u' y1
    have hum := hu'.mem
    have e1 := hS.2 _ _ _ _ _ _ hum hy1 (G.mul_mem _ _ _ _ hx hy)
    have e2 := hS.2 _ _ _ _ _ _ hum hy1 hx
    have e3 := hS.2 _ _ _ _ _ _ (G.mul_mem _ _ _ _ hum hx) hy1 hy
    have h0 := congrArg (fun v => μ v y1) (ih hu')
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_zero,
      LinearMap.zero_apply] at h0
    rw [e1, e2, map_smul, LinearMap.smul_apply, e3, smul_smul, sgn_add_right]
    linear_combination (norm := module) (sgn (K := K) j px * sgn (K := K) j py) • h0

/-- super (eq:id6): `x((⋯([a,b]y₁)⋯)y_n) = 0` for `n ≥ 2` and homogeneous `x` -/
theorem slem_id6 {n : ℕ} {i : ZMod 2} {u : V} (hu : SC G (n + 2) i u) {px : ZMod 2} {x : V}
    (hx : x ∈ G.part px) : μ x u = 0 := by
  induction n generalizing i u with
  | zero =>
    obtain _ | ⟨hu', hy⟩ := hu
    rename_i j u' y
    obtain _ | ⟨hc, hy1⟩ := hu'
    rename_i j' c y1
    obtain _ | _ := hc
    rename_i pa pb a b ha hb
    have hum := (SC.step (SC.base (G := G) ha hb) hy1).mem
    have e := hS.1 _ _ _ _ _ _ hum hx hy
    have hp := push_zero hS hδ (n := 0) (SC.step (SC.base (G := G) ha hb) hy1) hx hy
    have hY := slem_Y hS hδ hx ha hb hy hy1
    have h1 : sgn (K := K) (pa + pb + j') px • μ x (μ (μ (scom μ pa pb a b) y1) y) = 0 := by
      linear_combination (norm := module) e + hp + (sgn (K := K) (pa + pb + j') px * δ) • hY
    exact (smul_eq_zero.1 h1).resolve_left (sgn_ne_zero _ _)
  | succ n ih =>
    obtain _ | ⟨hu', hy⟩ := hu
    rename_i i' j u' y
    have hum := hu'.mem
    have e := hS.1 _ _ _ _ _ _ hum hx hy
    have hp := push_zero hS hδ (n := n + 1) hu' hx hy
    have hxu : μ x u' = 0 := ih hu'
    have hY : μ (μ x u') y = 0 := by rw [hxu, map_zero, LinearMap.zero_apply]
    have h1 : sgn (K := K) i' px • μ x (μ u' y) = 0 := by
      linear_combination (norm := module) e + hp + (sgn (K := K) i' px * δ) • hY
    exact (smul_eq_zero.1 h1).resolve_left (sgn_ne_zero _ _)

end notin2

end DNov
