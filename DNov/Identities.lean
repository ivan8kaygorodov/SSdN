import DNov.SS0

/-!
# §5: identities of `δ`-Novikov algebras (`lem:id1`–`lem:id3`)

Certificates for `linear_combination` were found by `scripts/idcert.py` (linear algebra over the
degree-4 consequences of (eq:dnov) and (eq:rc)).
-/

set_option linter.unusedSectionVars false

namespace DNov

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {δ : K} {μ : Mult K V}

/-- `lem:id1`, "in particular" (= (eq:id1) applied to `x`): `(x(yt))z = (x(yz))t` for `δ ≠ 1` -/
theorem lem_id1_elem (h : IsDNov δ μ) (hδ : δ ≠ 1) (x y z t : V) :
    μ (μ x (μ y t)) z = μ (μ x (μ y z)) t := by
  have e0 := h.1 (μ (x) (t)) (y) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e0
  have e1 := LinearMap.congr_fun (congrArg μ (h.1 x y z)) t
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e1
  have e2 := h.2 (x) (μ (y) (t)) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e2
  have e3 := LinearMap.congr_fun (congrArg μ (h.2 x y z)) t
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e3
  have e4 := h.1 (μ (x) (z)) (y) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e4
  have e5 := LinearMap.congr_fun (congrArg μ (h.1 x y t)) z
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e5
  have e6 := h.2 (x) (μ (y) (z)) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e6
  have e7 := LinearMap.congr_fun (congrArg μ (h.2 x y t)) z
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e7
  have e8 := h.2 (μ (x) (y)) (z) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e8
  have e9 := congrArg (μ y) (h.2 x z t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e9
  have e10 := h.2 (μ (y) (x)) (z) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e10
  have key : (δ - 1) • (μ (μ x (μ y t)) z - μ (μ x (μ y z)) t) = 0 := by
    linear_combination (norm := module) (-1 : K) • e0 + (δ : K) • e1 + (-1 : K) • e2 + (δ : K) • e3 + (1 : K) • e4 + (-δ : K) • e5 + (1 : K) • e6 + (-δ : K) • e7 + (-δ*(δ + 1) : K) • e8 + (-1 : K) • e9 + (δ^2 : K) • e10
  rw [smul_eq_zero] at key
  exact sub_eq_zero.1 (key.resolve_left (sub_ne_zero.2 hδ))

/-- `lem:id1` (eq:id2) applied to `x`: `y((xt)z) = δ²((yx)t)z + [2]((x(yt))z − δ((xy)t)z)`, `δ ≠ 1` -/
theorem lem_id1_id2 (h : IsDNov δ μ) (hδ : δ ≠ 1) (x y z t : V) :
    μ y (μ (μ x t) z) = δ ^ 2 • μ (μ (μ y x) t) z +
      (1 + δ) • (μ (μ x (μ y t)) z - δ • μ (μ (μ x y) t) z) := by
  have e0 := h.1 (μ (x) (t)) (y) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e0
  have e1 := h.2 (μ (x) (t)) (y) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e1
  have e2 := h.1 (μ (y) (t)) (x) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e2
  have e3 := h.2 (μ (y) (t)) (x) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e3
  have e4 := h.2 (x) (μ (y) (t)) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e4
  have e5 := h.2 (μ (x) (z)) (t) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e5
  have e6 := h.2 (x) (t) (μ (y) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e6
  have e7 := h.2 (y) (μ (x) (t)) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e7
  have e8 := h.2 (μ (y) (z)) (t) (x)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e8
  have e9 := h.2 (y) (t) (μ (x) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e9
  have e10 := h.1 (μ (x) (z)) (y) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e10
  have e11 := h.1 (x) (μ (y) (z)) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e11
  have e12 := LinearMap.congr_fun (congrArg μ (h.2 (x) (t) (y))) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e12
  have e13 := LinearMap.congr_fun (congrArg μ (h.1 (x) (y) (t))) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e13
  have e14 := LinearMap.congr_fun (congrArg μ (h.2 (x) (t) (z))) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e14
  have e15 := congrArg (μ (y)) (h.2 (x) (t) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e15
  have e16 := LinearMap.congr_fun (congrArg μ (h.2 (y) (t) (z))) (x)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e16
  have e17 := congrArg (μ (x)) (h.2 (y) (t) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e17
  have key : ((δ - 1)*(δ + 1)) • (μ y (μ (μ x t) z) - (δ ^ 2 • μ (μ (μ y x) t) z +
      (1 + δ) • (μ (μ x (μ y t)) z - δ • μ (μ (μ x y) t) z))) = 0 := by
    linear_combination (norm := module) (δ^2 : K) • e0 + (-δ : K) • e1 + (δ : K) • e2 + (-δ^2 : K) • e3 + (1 : K) • e4 + (-δ : K) • e5 + (δ^2 : K) • e6 + (δ : K) • e7 + (-δ^2 : K) • e8 + (δ : K) • e9 + (-1 : K) • e10 + (δ : K) • e11 + (-δ*(δ - 1)*(δ + 1) : K) • e12 + (δ*(δ - 1)*(δ + 1) : K) • e13 + (-δ : K) • e14 + (-1 : K) • e15 + (-δ^2 : K) • e16 + (-δ : K) • e17
  by_cases hm : δ = -1
  · subst hm
    clear key
    have f0 := h.1 (μ (x) (t)) (y) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f0
    have f1 := h.2 (μ (x) (t)) (y) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f1
    have f2 := h.2 (μ (x) (y)) (t) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f2
    have f3 := h.2 (μ (y) (x)) (t) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f3
    have f4 := h.2 (x) (μ (y) (t)) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f4
    have f5 := h.2 (μ (x) (z)) (t) (y)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f5
    have f6 := h.2 (x) (t) (μ (y) (z))
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f6
    have f7 := h.1 (μ (x) (z)) (y) (t)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f7
    have f8 := LinearMap.congr_fun (congrArg μ (h.2 (x) (t) (y))) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f8
    have f9 := LinearMap.congr_fun (congrArg μ (h.1 (x) (y) (t))) (z)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f9
    have f10 := LinearMap.congr_fun (congrArg μ (h.2 (x) (t) (z))) (y)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f10
    have f11 := congrArg (μ (y)) (h.2 (x) (t) (z))
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f11
    have f12 := LinearMap.congr_fun (congrArg μ (h.1 (x) (y) (z))) (t)
    try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at f12
    linear_combination (norm := module) (1/2 : K) • f0 + (-1/2 : K) • f1 + (1/2 : K) • f2 + (-1/2 : K) • f3 + (-1/2 : K) • f4 + (-1/2 : K) • f5 + (1/2 : K) • f6 + (1/2 : K) • f7 + (1 : K) • f8 + (-1/2 : K) • f9 + (-1/2 : K) • f10 + (1/2 : K) • f11 + (-1/2 : K) • f12
  rw [smul_eq_zero] at key
  exact sub_eq_zero.1 (key.resolve_left (by
    intro h0
    rcases mul_eq_zero.1 (show (δ - 1) * (δ + 1) = 0 by linear_combination h0) with h1 | h1
    · exact hδ (by linear_combination h1)
    · exact hm (by linear_combination h1)))


/-- `lem:id3` (A): anti-Novikov algebras satisfy `((xy)z)t = x((yz)t)` -/
theorem lem_id3_A (h : IsDNov (-1 : K) μ) (x y z t : V) :
    μ (μ (μ x y) z) t = μ x (μ (μ y z) t) := by
  have e0 := h.1 (μ (x) (t)) (y) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e0
  have e1 := h.2 (μ (x) (t)) (y) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e1
  have e2 := h.2 (μ (y) (t)) (x) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e2
  have e3 := h.2 (μ (x) (y)) (t) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e3
  have e4 := h.2 (μ (y) (x)) (t) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e4
  have e5 := h.2 (x) (μ (y) (t)) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e5
  have e6 := h.2 (μ (x) (z)) (t) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e6
  have e7 := h.2 (x) (t) (μ (y) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e7
  have e8 := h.2 (y) (μ (x) (t)) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e8
  have e9 := h.2 (μ (y) (z)) (t) (x)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e9
  have e10 := h.1 (μ (x) (z)) (y) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e10
  have e11 := h.1 (x) (μ (y) (z)) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e11
  have e12 := LinearMap.congr_fun (congrArg μ (h.2 (y) (t) (x))) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e12
  have e13 := LinearMap.congr_fun (congrArg μ (h.1 (x) (y) (t))) (z)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e13
  have e14 := LinearMap.congr_fun (congrArg μ (h.2 (x) (t) (z))) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e14
  have e15 := congrArg (μ (y)) (h.2 (x) (t) (z))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e15
  have e16 := LinearMap.congr_fun (congrArg μ (h.2 (y) (t) (z))) (x)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e16
  have e17 := LinearMap.congr_fun (congrArg μ (h.1 (x) (y) (z))) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e17
  linear_combination (norm := module) (-1/2 : K) • e0 + (-1/2 : K) • e1 + (1 : K) • e2 + (-1/2 : K) • e3 + (-1/2 : K) • e4 + (-1/2 : K) • e5 + (-1/2 : K) • e6 + (-1/2 : K) • e7 + (1 : K) • e8 + (1 : K) • e9 + (1/2 : K) • e10 + (1 : K) • e11 + (-1 : K) • e12 + (-1/2 : K) • e13 + (-1/2 : K) • e14 + (1/2 : K) • e15 + (1 : K) • e16 + (-1/2 : K) • e17


/-- `lem:id3` (B): bicommutative algebras satisfy `(xy)(zt) = (zt)(xy)` -/
theorem lem_id3_B (h : IsDNov (0 : K) μ) (x y z t : V) :
    μ (μ x y) (μ z t) = μ (μ z t) (μ x y) := by
  have e0 := h.1 (μ (z) (t)) (x) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e0
  have e1 := h.2 (x) (μ (z) (t)) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e1
  have e2 := h.2 (z) (μ (x) (t)) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e2
  have e3 := h.1 (x) (μ (z) (y)) (t)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e3
  have e4 := LinearMap.congr_fun (congrArg μ (h.1 (x) (z) (t))) (y)
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e4
  have e5 := congrArg (μ (x)) (h.2 (z) (t) (y))
  try simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] at e5
  linear_combination (norm := module) (1 : K) • e0 + (-1 : K) • e1 + (1 : K) • e2 + (1 : K) • e3 + (-1 : K) • e4 + (-1 : K) • e5

end DNov
