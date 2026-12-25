import DNov.Identities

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

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}

/-- `lem:id1` (eq:id3) applied to `x`:
`y(((xs)t)z) = δ³(((yx)s)t)z + [3]( ((x(ys))t)z − δ(((xy)s)t)z )` -/
theorem lem_id1_id3 (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x y s t z : V) :
    μ y (μ (μ (μ x s) t) z) = δ ^ 3 • μ (μ (μ (μ y x) s) t) z +
      (1 + δ + δ ^ 2) • (μ (μ (μ x (μ y s)) t) z - δ • μ (μ (μ (μ x y) s) t) z) := by
  have e0 := lem_id1_id2 h hδ1 (μ x s) y z t
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e0
  have e1 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.1 y x s)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e1
  have e2 := LinearMap.congr_fun (congrArg μ (h.2 x s (μ y t))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e2
  have e3 := LinearMap.congr_fun (congrArg μ (lem_id1_elem h hδ1 x y s t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e3
  have e4 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x s y)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e4
  linear_combination (norm := module) (1 : K) • e0 + (-δ^2 : K) • e1 + (δ + 1 : K) • e2 + (δ + 1 : K) • e3 + (-δ*(δ + 1) : K) • e4

/-- `X = ((x[a,b])t)z`, scaled form of (eq:id4) -/
lemma id2_X_scaled (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x a b z t : V) :
    (2 * δ ^ 2 * (1 + δ) ^ 2 : K) • μ (μ (μ x (μ a b - μ b a)) t) z = 0 := by
  simp only [map_sub, LinearMap.sub_apply, smul_sub]
  have e0 := h.1 a (μ (μ x t) z) b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e0
  have e1 := h.1 b (μ (μ x t) z) a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e1
  have e2 := h.1 a b (μ (μ x t) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e2
  have e3 := congrArg (μ a) (lem_id1_id2 h hδ1 x b z t)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e3
  have e4 := congrArg (μ b) (lem_id1_id2 h hδ1 x a z t)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e4
  have e5 := lem_id1_id2 h hδ1 (μ b x) a z t
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e5
  have e6 := lem_id1_id2 h hδ1 (μ a x) b z t
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e6
  have e7 := lem_id1_id2 h hδ1 x a z (μ b t)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e7
  have e8 := lem_id1_id2 h hδ1 x b z (μ a t)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e8
  have e9 := lem_id1_id3 h hδ1 x a b t z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e9
  have e10 := lem_id1_id3 h hδ1 x b a t z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e10
  have e11 := LinearMap.congr_fun (congrArg μ (congrArg (μ x) (h.1 a b t))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e11
  have e12 := LinearMap.congr_fun (congrArg μ (lem_id1_elem h hδ1 x a b t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e12
  have e13 := LinearMap.congr_fun (congrArg μ (lem_id1_elem h hδ1 x b a t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e13
  have e14 := lem_id1_id2 h hδ1 x ((1 : K) • (μ a b) + (-1 : K) • (μ b a)) z t
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e14
  have e15 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.1 a b x)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e15
  have e16 := LinearMap.congr_fun (congrArg μ (h.2 (μ x t) z a)) b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e16
  have e17 := h.2 (μ (μ x t) a) z b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e17
  have e18 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x t a)) b)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e18
  have e19 := LinearMap.congr_fun (congrArg μ (h.2 (μ x a) t b)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e19
  have e20 := congrArg (μ a) (h.2 (μ x t) z b)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e20
  have e21 := congrArg (μ a) (LinearMap.congr_fun (congrArg μ (h.2 x t b)) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e21
  have e22 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x b a)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e22
  have e23 := LinearMap.congr_fun (congrArg μ (h.2 x b (μ a t))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e23
  have e24 := LinearMap.congr_fun (congrArg μ (h.2 (μ x t) z b)) a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e24
  have e25 := h.2 (μ (μ x t) b) z a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e25
  have e26 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x t b)) a)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e26
  have e27 := LinearMap.congr_fun (congrArg μ (h.2 (μ x b) t a)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e27
  have e28 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 b x a)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e28
  have e29 := h.2 b a (μ (μ x t) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e29
  have e30 := h.2 (μ x t) z (μ a b)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e30
  have e31 := LinearMap.congr_fun (congrArg μ (h.2 x t (μ a b))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e31
  have e32 := congrArg (μ b) (h.2 (μ x t) z a)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e32
  have e33 := congrArg (μ b) (LinearMap.congr_fun (congrArg μ (h.2 x t a)) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e33
  have e34 := h.2 a b (μ (μ x t) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e34
  have e35 := h.2 (μ x t) z (μ b a)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e35
  have e36 := LinearMap.congr_fun (congrArg μ (h.2 x t (μ b a))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e36
  have e37 := LinearMap.congr_fun (congrArg μ (h.2 x a (μ b t))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e37
  have e38 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 a x b)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e38
  linear_combination (norm := module) (-δ*(δ + 1) : K) • e0 + (δ*(δ + 1) : K) • e1 + (-δ - 1 : K) • e2 + (-δ - 1 : K) • e3 + (δ + 1 : K) • e4 + (-δ^2*(δ + 1) : K) • e5 + (δ^2*(δ + 1) : K) • e6 + (-(δ + 1)^2 : K) • e7 + ((δ + 1)^2 : K) • e8 + (δ^2*(δ + 1) : K) • e9 + (-δ^2*(δ + 1) : K) • e10 + ((δ + 1)^3 : K) • e11 + (-δ*(δ + 1)^3 : K) • e12 + (δ*(δ + 1)^3 : K) • e13 + (δ*(δ + 1)^2 : K) • e14 + (δ^4*(δ + 1) : K) • e15 + (-δ^2*(δ + 1) : K) • e16 + (-δ^2*(δ + 1) : K) • e17 + (-δ^2*(δ + 1) : K) • e18 + (-δ^2*(δ + 1) : K) • e19 + (-δ*(δ + 1) : K) • e20 + (-δ*(δ + 1) : K) • e21 + (δ^2*(δ + 1)^2*(δ^2 + 1) : K) • e22 + (-δ*(δ + 1)^3 : K) • e23 + (δ^2*(δ + 1) : K) • e24 + (δ^2*(δ + 1) : K) • e25 + (δ^2*(δ + 1) : K) • e26 + (δ^2*(δ + 1) : K) • e27 + (-δ^3*(δ + 1)*(δ^2 - δ - 1) : K) • e28 + (δ^2*(δ + 1) : K) • e29 + (δ*(δ + 1) : K) • e30 + (δ*(δ + 1) : K) • e31 + (δ*(δ + 1) : K) • e32 + (δ*(δ + 1) : K) • e33 + (-δ^2*(δ + 1) : K) • e34 + (-δ*(δ + 1) : K) • e35 + (-δ*(δ + 1) : K) • e36 + (δ*(δ + 1)^3 : K) • e37 + (δ^3*(δ + 1)*(δ^2 - δ - 1) : K) • e38

/-- `(eq:XY1)` scaled: `δ(1+δ)(Y − (1+δ)X) = 0` -/
lemma id2_Y_scaled (h : IsDNov δ μ) (hδ1 : δ ≠ 1) (x a b z t : V) :
    (δ * (1 + δ) : K) • (μ (μ x (μ (μ a b - μ b a) t)) z - (1 + δ) • μ (μ (μ x (μ a b - μ b a)) t) z) = 0 := by
  simp only [map_sub, LinearMap.sub_apply, smul_sub]
  have e0 := h.1 a (μ (μ x t) z) b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e0
  have e1 := h.1 b (μ (μ x t) z) a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e1
  have e2 := lem_id1_id3 h hδ1 x a b t z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e2
  have e3 := lem_id1_id3 h hδ1 x b a t z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e3
  have e4 := lem_id1_id2 h hδ1 x ((1 : K) • (μ a b) + (-1 : K) • (μ b a)) z t
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e4
  have e5 := LinearMap.congr_fun (congrArg μ (h.2 (μ x t) z a)) b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e5
  have e6 := h.2 (μ (μ x t) a) z b
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e6
  have e7 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x t a)) b)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e7
  have e8 := LinearMap.congr_fun (congrArg μ (h.2 (μ x a) t b)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e8
  have e9 := congrArg (μ a) (h.2 (μ x t) z b)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e9
  have e10 := congrArg (μ a) (LinearMap.congr_fun (congrArg μ (h.2 x t b)) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e10
  have e11 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x b a)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e11
  have e12 := LinearMap.congr_fun (congrArg μ (h.2 (μ x t) z b)) a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e12
  have e13 := h.2 (μ (μ x t) b) z a
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e13
  have e14 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 x t b)) a)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e14
  have e15 := LinearMap.congr_fun (congrArg μ (h.2 (μ x b) t a)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e15
  have e16 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 b x a)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e16
  have e17 := h.2 b a (μ (μ x t) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e17
  have e18 := h.2 (μ x t) z (μ a b)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e18
  have e19 := LinearMap.congr_fun (congrArg μ (h.2 x t (μ a b))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e19
  have e20 := congrArg (μ b) (h.2 (μ x t) z a)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e20
  have e21 := congrArg (μ b) (LinearMap.congr_fun (congrArg μ (h.2 x t a)) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e21
  have e22 := h.2 a b (μ (μ x t) z)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e22
  have e23 := h.2 (μ x t) z (μ b a)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e23
  have e24 := LinearMap.congr_fun (congrArg μ (h.2 x t (μ b a))) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e24
  have e25 := LinearMap.congr_fun (congrArg μ (LinearMap.congr_fun (congrArg μ (h.2 a x b)) t)) z
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e25
  linear_combination (norm := module) (1 : K) • e0 + (-1 : K) • e1 + (1 : K) • e2 + (-1 : K) • e3 + (-δ : K) • e4 + (δ : K) • e5 + (δ : K) • e6 + (δ : K) • e7 + (δ : K) • e8 + (1 : K) • e9 + (1 : K) • e10 + (δ^2*(δ + 1) : K) • e11 + (-δ : K) • e12 + (-δ : K) • e13 + (-δ : K) • e14 + (-δ : K) • e15 + (-δ^3 : K) • e16 + (-δ : K) • e17 + (-1 : K) • e18 + (-1 : K) • e19 + (-1 : K) • e20 + (-1 : K) • e21 + (δ : K) • e22 + (1 : K) • e23 + (1 : K) • e24 + (δ^3 : K) • e25

section id2

variable (h : IsDNov δ μ) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1)
include h hδ

/-- **`lem:id2` (eq:id4)**: `((x[a,b])t)z = 0` (equivalently `((xz)t)[a,b] = 0`) -/
theorem lem_id2_X (x a b z t : V) : μ (μ (μ x (μ a b - μ b a)) t) z = 0 := by
  have e := id2_X_scaled h hδ.2.1 x a b z t
  rw [smul_eq_zero] at e
  refine e.resolve_left ?_
  have h1 : (1 + δ) ≠ 0 := fun h0 => hδ.2.2 (by linear_combination h0)
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hδ.1)) (pow_ne_zero _ h1)

/-- (eq:id4) in the form of the paper: `((xz)t)[a,b] = 0` -/
theorem lem_id2_id4 (x a b z t : V) : μ (μ (μ x z) t) (μ a b - μ b a) = 0 := by
  rw [h.2 (μ x z) t, h.2 x z, lem_id2_X h hδ]

/-- **`lem:id2` (eq:id5)**: `(x([a,b]t))z = 0` -/
theorem lem_id2_Y (x a b z t : V) : μ (μ x (μ (μ a b - μ b a) t)) z = 0 := by
  have e := id2_Y_scaled h hδ.2.1 x a b z t
  rw [lem_id2_X h hδ, smul_zero, sub_zero, smul_eq_zero] at e
  refine e.resolve_left (mul_ne_zero hδ.1 fun h0 => hδ.2.2 (by linear_combination h0))

end id2

/-- left-normed products `(⋯((c y₁) y₂)⋯) y_k` -/
def lfold (μ : Mult K V) : V → List V → V
  | c, [] => c
  | c, y :: ys => lfold μ (μ c y) ys

lemma lfold_mul (h : IsDNov δ μ) (ys : List V) (c w : V) :
    μ (lfold μ c ys) w = lfold μ (μ c w) ys := by
  induction ys generalizing c with
  | nil => rfl
  | cons y ys ih => simp only [lfold]; rw [ih, h.2]

lemma lfold_lin (ys : List V) (p q : V) (r : K) :
    lfold μ (p - r • q) ys = lfold μ p ys - r • lfold μ q ys := by
  induction ys generalizing p q with
  | nil => rfl
  | cons y ys ih => simp only [lfold]; rw [map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, ih]

lemma lfold_zero (ys : List V) : lfold μ 0 ys = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [lfold, map_zero, LinearMap.zero_apply, ih]

lemma lfold_append (ys : List V) (c y : V) : lfold μ c (ys ++ [y]) = μ (lfold μ c ys) y := by
  induction ys generalizing c with
  | nil => rfl
  | cons y' ys ih => simp only [List.cons_append, lfold, ih]

section id6
variable (h : IsDNov δ μ) (hδ : δ ≠ 0 ∧ δ ≠ 1 ∧ δ ≠ -1)
include h hδ

lemma id6_base (x a b p q : V) : μ x (μ (μ (μ a b - μ b a) p) q) = 0 := by
  simp only [map_sub, LinearMap.sub_apply]
  have e0 := h.1 (μ (μ a b) p) x q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e0
  have e1 := h.1 (μ (μ b a) p) x q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e1
  have e2 := LinearMap.congr_fun (congrArg μ (h.1 (μ a b) x q)) p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e2
  have e3 := LinearMap.congr_fun (congrArg μ (h.1 (μ b a) x q)) p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e3
  have e4 := lem_id2_X h hδ x a b p q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e4
  have e5 := lem_id2_Y h hδ x a b p q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e5
  have e6 := lem_id2_Y h hδ x a b q p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e6
  have e7 := h.2 (μ (μ b a) p) x q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e7
  have e8 := h.2 (μ (μ a b) p) x q
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e8
  have e9 := LinearMap.congr_fun (congrArg μ (h.2 (μ a b) x q)) p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e9
  have e10 := h.2 (μ (μ a b) q) x p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e10
  have e11 := LinearMap.congr_fun (congrArg μ (h.2 (μ a b) q p)) x
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e11
  have e12 := h.2 (μ a b) p (μ x q)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e12
  have e13 := LinearMap.congr_fun (congrArg μ (h.2 (μ b a) x q)) p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e13
  have e14 := h.2 (μ (μ b a) q) x p
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e14
  have e15 := LinearMap.congr_fun (congrArg μ (h.2 (μ b a) q p)) x
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e15
  have e16 := h.2 (μ b a) p (μ x q)
  try simp only [map_sub, map_smul, map_add, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply] at e16
  linear_combination (norm := module) (1 : K) • e0 + (-1 : K) • e1 + (-1 : K) • e2 + (1 : K) • e3 + (-δ : K) • e4 + (1 : K) • e5 + (δ : K) • e6 + (δ : K) • e7 + (-δ : K) • e8 + (δ : K) • e9 + (δ : K) • e10 + (δ : K) • e11 + (1 : K) • e12 + (-δ : K) • e13 + (-δ : K) • e14 + (-δ : K) • e15 + (-1 : K) • e16


/-- **`lem:id2` (eq:id6)**: `x((⋯(([a,b]y₁)y₂)⋯)y_k) = 0` for `k ≥ 2` -/
theorem lem_id2_id6 (a b : V) (ys : List V) (hk : 2 ≤ ys.length) (x : V) :
    μ x (lfold μ (μ a b - μ b a) ys) = 0 := by
  induction ys using List.reverseRecOn generalizing x with
  | nil => simp at hk
  | append_singleton ys y ih =>
    by_cases hl : 2 ≤ ys.length
    · rw [lfold_append]
      set c := μ a b - μ b a
      set u := lfold μ c ys
      have hxu : μ x u = 0 := ih hl x
      have e1 := h.1 u x y
      rw [hxu, map_zero, LinearMap.zero_apply, smul_zero, zero_sub] at e1
      have e2 : μ x (μ u y) = lfold μ (μ x (μ c y) - δ • μ (μ x c) y) ys := by
        have e3 := h.1 c x y
        have : μ x (μ c y) - δ • μ (μ x c) y = μ c (μ x y) - δ • μ (μ c x) y := by
          linear_combination (norm := module) e3
        rw [this, lfold_lin, ← lfold_mul h, ← lfold_mul h, ← lfold_mul h ys c x]
        linear_combination (norm := module) e1
      rw [e2]
      obtain ⟨y1, rest, rfl⟩ : ∃ y1 rest, ys = y1 :: rest := by
        cases ys with
        | nil => simp at hl
        | cons y1 rest => exact ⟨y1, rest, rfl⟩
      simp only [lfold]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, lem_id2_Y h hδ,
        lem_id2_X h hδ, smul_zero, sub_zero, lfold_zero]
    · have : ys.length = 1 := by simp at hk; omega
      obtain ⟨y1, rfl⟩ := List.length_eq_one_iff.1 this
      exact id6_base h hδ x a b y1 y

end id6

end DNov
