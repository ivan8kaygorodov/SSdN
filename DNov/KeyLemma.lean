import DNov.Rnil
import DNov.QuotAlg

/-!
# §1.4: the key lemma

Setting of §1.4: `δ ∉ {0, 1}`, `𝔄` a finite-dimensional `δ`-Novikov algebra (over an algebraically
closed field) with a nonzero root `λ` such that every root is `δ^{-k} λ`; `z₀` with `λ(z₀) = 1`.
We put `E = ∑_κ κ(z₀) π_κ` (so `E = c_κ` on `𝔄_κ`, `κ = c_κ λ`) and `N_y = R_y − λ(y) E`.

* `lem_form_A`, `lem_form_B`, `lem_form_C` — Lemma `lem:form`;
* `lem_rho` — Lemma `lem:rho`;
* `lem_key` — Lemma `lem:key`;
* `prop_I_*` — Proposition `prop:I`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  {δ : K} {μ : Mult K V}

/-- the finite set of roots `Λ(𝔄)` -/
noncomputable def roots (h : IsDNov δ μ) : Finset (Module.Dual K V) :=
  (root_decomp (RComm.of_dnov h)).2.2.toFinset

variable (h : IsDNov δ μ)

lemma mem_roots {κ : Module.Dual K V} : κ ∈ roots h ↔ rsD μ κ ≠ ⊥ := by
  simp [roots, rsD]

lemma piR_eq_zero_of_not_root {κ : Module.Dual K V} (hκ : κ ∉ roots h) (x : V) : piR h κ x = 0 := by
  have := piR_mem h κ x
  rw [mem_roots, not_not] at hκ
  have : piR h κ x ∈ rsD μ κ := this
  rwa [hκ, Submodule.mem_bot] at this

/-- `x = ∑_{κ ∈ Λ} π_κ x` -/
lemma sum_piR (x : V) : x = ∑ κ ∈ roots h, piR h κ x := by
  classical
  have hs := sum_proj (p := rsD μ) (root_decompD (RComm.of_dnov h)).2
    (root_decompD (RComm.of_dnov h)).1 x
  conv_lhs => rw [hs]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro κ hκ
    by_contra hn
    rw [DFinsupp.mem_support_iff] at hκ
    apply hκ
    have := piR_eq_zero_of_not_root h hn x
    exact Subtype.ext this
  · intro κ hκ
    have : κ ∉ ((decompEquiv _ _).symm x).support := (Finset.mem_sdiff.1 hκ).2
    rw [DFinsupp.notMem_support_iff] at this
    unfold piR; rw [proj_apply, this]; rfl
  · intros; rfl

open Classical in
lemma piR_of_mem {κ l : Module.Dual K V} {x : V} (hx : x ∈ rsD μ l) :
    piR h κ x = if κ = l then x else 0 := by
  classical
  unfold piR
  rw [proj_of_mem _ _ hx]

lemma mem_rsD_eq_zero {κ : Module.Dual K V} (hκ : κ ∉ roots h) {x : V} (hx : x ∈ rsD μ κ) : x = 0 := by
  rw [mem_roots, not_not] at hκ; rw [hκ] at hx; simpa using hx

lemma pow_sub_index_eq_zero (f : End K V) (a : K) {x : V} (hx : x ∈ f.maxGenEigenspace a) :
    ((f - a • (1 : End K V)) ^ maxGenEigenspaceIndex f a) x = 0 := by
  rw [maxGenEigenspace_eq] at hx
  exact mem_genEigenspace_nat.1 hx

/-- the standing assumptions of §1.4 -/
structure KeySet (h : IsDNov δ μ) where
  l : Module.Dual K V
  z0 : V
  hδ0 : δ ≠ 0
  hδ1 : δ ≠ 1
  hl : rsD μ l ≠ ⊥
  hz0 : l z0 = 1
  hΛ : ∀ κ ∈ roots h, ∃ k : ℕ, κ = (δ⁻¹) ^ k • l

namespace KeySet

variable {h} (S : KeySet h)

lemma root_eq {κ : Module.Dual K V} (hκ : κ ∈ roots h) : κ = κ S.z0 • S.l := by
  obtain ⟨k, rfl⟩ := S.hΛ κ hκ
  simp [S.hz0]

lemma root_z0_ne {κ : Module.Dual K V} (hκ : κ ∈ roots h) : κ S.z0 ≠ 0 := by
  obtain ⟨k, rfl⟩ := S.hΛ κ hκ
  simp [S.hz0, S.hδ0]

/-- `E = ∑ κ(z₀) π_κ` -/
noncomputable def E : End K V := ∑ κ ∈ roots h, κ S.z0 • piR h κ

/-- `N_y = R_y − λ(y) E` -/
noncomputable def N (y : V) : End K V := R μ y - S.l y • S.E

lemma E_apply_of_mem {κ : Module.Dual K V} {x : V} (hx : x ∈ rsD μ κ) : S.E x = κ S.z0 • x := by
  classical
  unfold E
  rw [LinearMap.sum_apply]
  by_cases hκ : κ ∈ roots h
  · rw [Finset.sum_eq_single κ]
    · simp [piR_of_mem h hx]
    · intro b _ hb; simp [piR_of_mem h hx, hb]
    · intro hn; exact absurd hκ hn
  · rw [mem_rsD_eq_zero h hκ hx]; simp

lemma E_apply (x : V) : S.E x = ∑ κ ∈ roots h, κ S.z0 • piR h κ x := by
  simp [E, LinearMap.sum_apply]

lemma E_mul (x y : V) : S.E (μ x y) = μ (S.E x) y := by
  rw [E_apply, E_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [piR_comm, map_smul, LinearMap.smul_apply]

lemma E_comm_R (y : V) : Commute S.E (R μ y) :=
  LinearMap.ext fun x => by simp [Module.End.mul_apply, E_mul]

lemma N_apply_of_mem {κ : Module.Dual K V} (hκ : κ ∈ roots h) {x : V} (hx : x ∈ rsD μ κ) (y : V) :
    S.N y x = μ x y - κ y • x := by
  rw [N, LinearMap.sub_apply, LinearMap.smul_apply, E_apply_of_mem S hx, R_apply, smul_smul]
  congr 2
  conv_rhs => rw [S.root_eq hκ]
  simp [mul_comm]

lemma N_mem {κ : Module.Dual K V} {x : V} (hx : x ∈ rsD μ κ) (y : V) : S.N y x ∈ rsD μ κ := by
  rw [N, LinearMap.sub_apply, LinearMap.smul_apply, E_apply_of_mem S hx, R_apply]
  exact Submodule.sub_mem _ (rs_invariant (RComm.of_dnov h) κ y hx)
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hx))

lemma N_pow_of_mem {κ : Module.Dual K V} (hκ : κ ∈ roots h) (y : V) (j : ℕ) :
    ∀ x ∈ rsD μ κ, ((S.N y) ^ j) x = ((R μ y - κ y • (1 : End K V)) ^ j) x := by
  induction j with
  | zero => intros; simp
  | succ j ih =>
    intro x hx
    rw [pow_succ, Module.End.mul_apply, ih _ (S.N_mem hx y), N_apply_of_mem S hκ hx, pow_succ,
      Module.End.mul_apply]
    simp

/-- Lemma `lem:form` (A) -/
theorem lem_form_A (x y : V) : μ x y = S.l y • S.E x + S.N y x := by
  simp [N]

/-- Lemma `lem:form` (B): `N_y` is nilpotent -/
theorem lem_form_B_nil (y : V) : IsNilpotent (S.N y) := by
  let k := ∑ κ ∈ roots h, maxGenEigenspaceIndex (R μ y) (κ y)
  refine ⟨k, LinearMap.ext fun x => ?_⟩
  rw [sum_piR h x, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  rw [S.N_pow_of_mem hκ y k _ (piR_mem h κ x)]
  have hle : maxGenEigenspaceIndex (R μ y) (κ y) ≤ k := by
    classical
    exact Finset.single_le_sum (f := fun κ : Module.Dual K V => maxGenEigenspaceIndex (R μ y) (κ y))
      (fun _ _ => Nat.zero_le _) hκ
  refine pow_apply_eq_zero_of_le (pow_sub_index_eq_zero _ _ ?_) hle
  have := (Submodule.mem_iInf _).1 (piR_mem h κ x) y
  exact this

/-- Lemma `lem:form` (B): the `N_y` commute with each other and with `E` -/
theorem lem_form_B_comm (y z : V) : Commute (S.N y) (S.N z) ∧ Commute S.E (S.N y) := by
  have hR := (RComm.of_dnov h) y z
  constructor
  · unfold N
    have h1 : Commute (R μ y) (R μ z) := hR
    have h2 : Commute (R μ y) S.E := (S.E_comm_R y).symm
    have h3 : Commute S.E (R μ z) := S.E_comm_R z
    exact (h1.sub_right (h2.smul_right _)).sub_left
      ((h3.sub_right ((Commute.refl S.E).smul_right _)).smul_left _)
  · unfold N
    exact (S.E_comm_R y).sub_right ((Commute.refl _).smul_right _)

/-- the inverse of `E` -/
noncomputable def Einv : End K V := ∑ κ ∈ roots h, (κ S.z0)⁻¹ • piR h κ

/-- Lemma `lem:form` (C): `E` is invertible and acts on `𝔄_κ` as `κ(z₀)` -/
theorem lem_form_C : S.E * S.Einv = 1 ∧ S.Einv * S.E = 1 ∧
    ∀ κ x, x ∈ rsD μ κ → S.E x = κ S.z0 • x := by
  have key : ∀ (a b : Module.Dual K V → K), (∀ κ ∈ roots h, a κ * b κ = 1) →
      (∑ κ ∈ roots h, a κ • piR h κ) * (∑ κ ∈ roots h, b κ • piR h κ) = 1 := by
    intro a b hab
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, Module.End.one_apply]
    conv_rhs => rw [sum_piR h x]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single κ]
    · rw [LinearMap.smul_apply, map_smul, piR_of_mem h (piR_mem h κ x), if_pos rfl, smul_smul,
        hab κ hκ, one_smul]
    · intro b' _ hb'
      rw [LinearMap.smul_apply, map_smul, piR_of_mem h (piR_mem h b' x), if_neg (Ne.symm hb'),
        smul_zero]
    · intro hn; exact absurd hκ hn
  refine ⟨key _ _ fun κ hκ => mul_inv_cancel₀ (S.root_z0_ne hκ),
    key _ _ fun κ hκ => inv_mul_cancel₀ (S.root_z0_ne hκ), fun κ x hx => S.E_apply_of_mem hx⟩

/-- `ρ(y) = λ(y z₀)` -/
noncomputable def ρ (y : V) : K := S.l (μ y S.z0)

/-- `θ(y) = λ(M y)`, `M = N_{z₀}` -/
noncomputable def θ (y : V) : K := S.l (S.N S.z0 y)

lemma kill {v : V} (hv : v ∈ rsD μ S.l) (h0 : δ • μ v S.z0 - v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨k, hk⟩ := (mem_rs.1 hv) S.z0
  rw [S.hz0] at hk
  apply S.hδ1
  refine (eig_unique (f := δ • R μ S.z0) hv0 ((mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
    ((mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩))
  · have e : δ • R μ S.z0 - δ • (1 : End K V) = δ • (R μ S.z0 - (1 : K) • (1 : End K V)) := by module
    rw [e, smul_pow, LinearMap.smul_apply, hk, smul_zero]
  · simpa using h0

/-- Lemma `lem:rho`: `λ(yz) = λ(z) ρ(y)` -/
theorem lem_rho (y z : V) : S.l (μ y z) = S.l z * S.ρ y := by
  obtain ⟨w, hw, hw0, hwe⟩ := exists_common_eigvec (RComm.of_dnov h) S.l S.hl
  have hπw : piR h S.l w = w := by rw [piR_of_mem h hw, if_pos rfl]
  let c : V → K := fun z => δ * S.l y * S.l z - S.l (μ y z)
  have hstar : ∀ z, δ • μ (μ y w) z - S.l z • μ y w = c z • w := by
    intro z
    have := h.1 w y z
    rw [hwe y, map_smul, LinearMap.smul_apply, hwe (μ y z), hwe z, map_smul] at this
    simp only [c, sub_smul, mul_smul]
    linear_combination (norm := module) -this
  set u := piR h S.l (μ y w)
  have hu : ∀ z, δ • μ u z - S.l z • u = c z • w := by
    intro z
    have := congrArg (piR h S.l) (hstar z)
    rwa [map_sub, map_smul, map_smul, map_smul, piR_comm, hπw] at this
  have hdz : (δ - 1) ≠ 0 := sub_ne_zero.2 S.hδ1
  set a := (δ - 1)⁻¹ * c S.z0 with ha
  have hca : c S.z0 = (δ - 1) * a := by rw [ha]; field_simp
  have huw : u = a • w := by
    have hv := S.kill (v := u - a • w)
      (Submodule.sub_mem _ (piR_mem h S.l _) (Submodule.smul_mem _ _ hw)) (by
        have h1 := hu S.z0
        rw [S.hz0, one_smul, hca] at h1
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hwe, S.hz0,
          one_smul]
        linear_combination (norm := module) h1)
    exact sub_eq_zero.1 hv
  have hcz : ∀ z, c z = S.l z * c S.z0 := by
    intro z
    have h1 := hu z
    rw [huw, map_smul, LinearMap.smul_apply, hwe] at h1
    have h2 : (δ * (a * S.l z) - S.l z * a - c z) • w = 0 := by
      linear_combination (norm := module) h1
    have h3 := (smul_eq_zero.1 h2).resolve_right hw0
    rw [hca]
    linear_combination -h3
  have := hcz z
  simp only [c, S.hz0, mul_one] at this
  simp only [ρ]
  linear_combination -this

lemma l_N (z y : V) : S.l (S.N z y) = S.l z * (S.ρ y - S.l (S.E y)) := by
  simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, R_apply, map_sub, map_smul, smul_eq_mul,
    S.lem_rho y z]
  ring

lemma θ_eq (y : V) : S.θ y = S.ρ y - S.l (S.E y) := by
  rw [θ, l_N, S.hz0, one_mul]

lemma l_N' (z y : V) : S.l (S.N z y) = S.l z * S.θ y := by rw [l_N, θ_eq]

lemma E_comm_N (y : V) (x : V) : S.E (S.N y x) = S.N y (S.E x) := by
  have := (S.lem_form_B_comm y y).2
  rw [← Module.End.mul_apply, this.eq, Module.End.mul_apply]

lemma N_comm_N (y z : V) (x : V) : S.N y (S.N z x) = S.N z (S.N y x) := by
  have := (S.lem_form_B_comm y z).1
  rw [← Module.End.mul_apply, this.eq, Module.End.mul_apply]

/-- Lemma `lem:key`: `λ(N_z x) = 0` -/
theorem lem_key [CharZero K] (z x : V) : S.l (S.N z x) = 0 := by
  -- Step 1
  have step1 : ∀ x y, S.ρ (μ x y) = S.ρ (μ y x) := by
    intro x y
    have := congrArg S.l (h.1 x y S.z0)
    simp only [map_sub, map_smul, smul_eq_mul] at this
    rw [S.lem_rho x (μ y S.z0), S.lem_rho y (μ x S.z0)] at this
    simp only [ρ] at this ⊢
    have h0 := S.hδ0
    have : δ * (S.l (μ (μ x y) S.z0) - S.l (μ (μ y x) S.z0)) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h0)
  set M := S.N S.z0
  have ρ_split : ∀ u, S.ρ u = S.l (S.E u) + S.θ u := fun u => by rw [θ_eq]; ring
  -- Step 2: (eq:lin)
  set c := S.ρ (S.E S.z0) + S.θ (S.E S.z0) + S.θ (M S.z0)
  have hlin : ∀ x, S.l (S.E (S.E x)) + 2 * S.θ (S.E x) + S.θ (M x) = c * S.l x := by
    intro x
    have h1 : μ x S.z0 = S.E x + M x := by rw [S.lem_form_A x S.z0, S.hz0, one_smul]
    have h2 : μ S.z0 x = S.l x • S.E S.z0 + S.N x S.z0 := S.lem_form_A S.z0 x
    have e1 : S.ρ (μ x S.z0) = S.l (S.E (S.E x)) + 2 * S.θ (S.E x) + S.θ (M x) := by
      rw [ρ_split, h1]
      simp only [θ, map_add]
      rw [E_comm_N]; ring
    have e2 : S.ρ (μ S.z0 x) = S.l x * c := by
      rw [ρ_split, h2]
      simp only [θ, map_add, map_smul, smul_eq_mul]
      rw [E_comm_N, S.l_N', N_comm_N, S.l_N']
      simp only [c, ρ_split (S.E S.z0), θ, S.hz0]
      rw [S.l_N' x]; simp only [θ]; ring
    rw [← e1, step1, e2, mul_comm]
  -- Step 3: the recurrence for `f k x = λ(M^k x)`
  let f : ℕ → V → K := fun k x => S.l ((M ^ k) x)
  have hEM : ∀ k x, S.E ((M ^ k) x) = (M ^ k) (S.E x) := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih => intro x; simp only [pow_succ', Module.End.mul_apply]; rw [E_comm_N, ih]
  have hrec : ∀ k x, f k (S.E (S.E x)) - c * f k x + 2 * f (k + 1) (S.E x) + f (k + 2) x = 0 := by
    intro k x
    have := hlin ((M ^ k) x)
    simp only [θ] at this
    simp only [f, pow_succ', Module.End.mul_apply] at *
    rw [hEM, hEM] at this
    linear_combination this
  -- Step 4
  obtain ⟨m, hm⟩ := S.lem_form_B_nil S.z0
  have hf0 : ∀ k, m ≤ k → ∀ x, f k x = 0 := by
    intro k hk x
    simp only [f]
    rw [show M ^ k = M ^ (k - m) * M ^ m by rw [← pow_add, Nat.sub_add_cancel hk], hm, mul_zero]
    simp
  have hdec : ∀ k, (∀ x, f k (S.E (S.E x) - c • x) = 0) →
      (∀ x, S.E (S.E x) = c • x → f k (S.E x) = 0) → ∀ x, f k x = 0 := by
    intro k h1 h2 x
    rw [sum_piR h x]
    simp only [f, map_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    set v := piR h κ x
    have hv : v ∈ rsD μ κ := piR_mem h κ x
    have hE : ∀ (a : K), S.E (a • v) = (κ S.z0 * a) • v := fun a => by
      rw [map_smul, S.E_apply_of_mem hv, smul_smul, mul_comm]
    by_cases hc : κ S.z0 * κ S.z0 = c
    · have hb := S.root_z0_ne hκ
      have e : v = S.E ((κ S.z0)⁻¹ • v) := by rw [hE, mul_inv_cancel₀ hb, one_smul]
      have := h2 ((κ S.z0)⁻¹ • v) (by
        rw [hE, hE, smul_smul, ← hc]; congr 1; field_simp)
      rw [e]; exact this
    · have hc' : κ S.z0 * κ S.z0 - c ≠ 0 := sub_ne_zero.2 hc
      have e : v = S.E (S.E ((κ S.z0 * κ S.z0 - c)⁻¹ • v)) - c • ((κ S.z0 * κ S.z0 - c)⁻¹ • v) := by
        rw [hE, hE, smul_smul, ← sub_smul]
        conv_lhs => rw [← one_smul K v]
        congr 1
        have hc2 : κ S.z0 ^ 2 - c ≠ 0 := by rwa [pow_two]
        field_simp
      rw [e]; exact h1 _
  have hall : ∀ n k, m ≤ k + n → 1 ≤ k → ∀ x, f k x = 0 := by
    intro n
    induction n with
    | zero => intro k hk _; exact hf0 k (by omega)
    | succ n ih =>
      intro k hk hk1
      have hk1' := ih (k + 1) (by omega) (by omega)
      have hk2' := ih (k + 2) (by omega) (by omega)
      refine hdec k (fun x => ?_) (fun x hx => ?_)
      · have := hrec k x
        rw [hk1', hk2'] at this
        simp only [f, map_sub, map_smul, smul_eq_mul] at this ⊢
        linear_combination this
      · have := hrec (k - 1) x
        rw [Nat.sub_add_cancel hk1, show k - 1 + 2 = k + 1 by omega, hk1', hx] at this
        simp only [f, map_smul, smul_eq_mul] at this ⊢
        have h2 : (2 : K) * S.l ((M ^ k) (S.E x)) = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hθ : ∀ x, S.θ x = 0 := fun x => by
    have := hall m 1 (by omega) le_rfl x
    simpa [f, θ] using this
  rw [S.l_N', hθ, mul_zero]

/-- `𝓘 = {x : λ(E^j x) = 0 ∀ j}` -/
noncomputable def I : Submodule K V := ⨅ j : ℕ, LinearMap.ker (S.l ∘ₗ (S.E ^ j))

lemma mem_I {x : V} : x ∈ S.I ↔ ∀ j : ℕ, S.l ((S.E ^ j) x) = 0 := by
  simp [I]

lemma E_pow_N (j : ℕ) (y x : V) : (S.E ^ j) (S.N y x) = S.N y ((S.E ^ j) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => simp only [pow_succ', Module.End.mul_apply]; rw [ih, E_comm_N]

lemma N_mem_I [CharZero K] (y x : V) : S.N y x ∈ S.I :=
  S.mem_I.2 fun j => by rw [E_pow_N, S.lem_key]

lemma E_mem_I {x : V} (hx : x ∈ S.I) : S.E x ∈ S.I :=
  S.mem_I.2 fun j => by rw [← Module.End.mul_apply, ← pow_succ]; exact S.mem_I.1 hx (j + 1)

lemma l_of_mem_I {x : V} (hx : x ∈ S.I) : S.l x = 0 := by simpa using S.mem_I.1 hx 0

/-- `prop:I` (A): `𝓘` is an ideal containing all `N_y(𝔄)` -/
theorem prop_I_A_ideal [CharZero K] : IsIdeal μ S.I := by
  intro y x hx
  constructor
  · rw [S.lem_form_A y x, S.l_of_mem_I hx, zero_smul, zero_add]; exact S.N_mem_I x y
  · rw [S.lem_form_A x y]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (S.E_mem_I hx)) (S.N_mem_I y x)

lemma I_closed [CharZero K] : ∀ x ∈ S.I, ∀ y ∈ S.I, μ x y ∈ S.I :=
  fun x hx y _ => (S.prop_I_A_ideal y x hx).2

/-- `prop:I` (A): `𝓘` is right nilpotent -/
theorem prop_I_A_rnil [CharZero K] : IsRightNil (subMult μ S.I S.I_closed) := by
  rw [lem_rnil]
  · intro x
    obtain ⟨k, hk⟩ := S.lem_form_B_nil x
    refine ⟨k, LinearMap.ext fun w => Subtype.ext ?_⟩
    have e : ∀ (j : ℕ) (w : S.I),
        (((R (subMult μ S.I S.I_closed) x) ^ j) w : V) = ((S.N x) ^ j) w := by
      intro j
      induction j with
      | zero => intro w; simp
      | succ j ih =>
        intro w
        rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih, pow_succ',
          Module.End.mul_apply, S.lem_form_A, S.l_of_mem_I x.2, zero_smul, zero_add]
    rw [e, hk]; simp
  · intro y z
    ext w
    have := congrArg (fun f : End K V => f w) ((RComm.of_dnov h) y z)
    simpa [Module.End.mul_apply] using this

end KeySet

/-- ideals are invariant under the projections `π_κ` -/
theorem ideal_piR {J : Submodule K V} (hJ : IsIdeal μ J) (κ : Module.Dual K V) {x : V}
    (hx : x ∈ J) : piR h κ x ∈ J := by
  let fJ : V → End K J := fun y => (R μ y).restrict (fun w hw => (hJ y w hw).2)
  have hfJ : ∀ y (w : J), (fJ y w : V) = μ w y := fun _ _ => rfl
  have hcomm : ∀ y z, Commute (fJ y) (fJ z) := by
    intro y z; ext w
    have := congrArg (fun f : End K V => f w) ((RComm.of_dnov h) y z)
    simp only [Module.End.mul_apply, R_apply] at this
    show (fJ y (fJ z w) : V) = fJ z (fJ y w)
    rw [hfJ, hfJ, hfJ, hfJ]; exact this
  have htop : ⨆ χ : V → K, ⨅ y, (fJ y).maxGenEigenspace (χ y) = ⊤ :=
    iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _
      (fun i j _ => hcomm i j) fun i => iSup_maxGenEigenspace_eq_top _
  have hxJ : (⟨x, hx⟩ : J) ∈ ⨆ χ : V → K, ⨅ y, (fJ y).maxGenEigenspace (χ y) :=
    htop ▸ Submodule.mem_top
  suffices H : ∀ w : J, w ∈ (⨆ χ : V → K, ⨅ y, (fJ y).maxGenEigenspace (χ y)) →
      piR h κ (w : V) ∈ J from H _ hxJ
  intro w hw
  induction hw using Submodule.iSup_induction' with
  | mem χ w hw =>
    have hw' : (w : V) ∈ rs μ χ := by
      rw [mem_rs]
      intro y
      obtain ⟨k, hk⟩ := (mem_iInf_maxGenEigenspace_iff _ _ _).1 hw y
      refine ⟨k, ?_⟩
      have e : ∀ (j : ℕ) (w : J), (((fJ y - χ y • (1 : End K J)) ^ j) w : V) =
          ((R μ y - χ y • (1 : End K V)) ^ j) w := by
        intro j
        induction j with
        | zero => intro w; simp
        | succ j ih => intro w; simp only [pow_succ', Module.End.mul_apply]; rw [← ih]; rfl
      rw [← e, hk]; rfl
    by_cases h0 : (w : V) = 0
    · rw [h0, map_zero]; exact J.zero_mem
    · let l' := rs_toDual (RComm.of_dnov h) hw' h0
      have hl' : (w : V) ∈ rsD μ l' := hw'
      rw [piR_of_mem h hl']
      split_ifs
      · exact w.2
      · exact J.zero_mem
  | zero => simp
  | add a b _ _ ha hb => simpa using J.add_mem ha hb

namespace KeySet

variable {h} (S : KeySet h)

/-- `prop:I` (B): every proper ideal is contained in `𝓘` -/
theorem prop_I_B {J : Submodule K V} (hJ : IsIdeal μ J) (hne : J ≠ ⊤) : J ≤ S.I := by
  have hE : ∀ x ∈ J, S.E x ∈ J := fun x hx => by
    rw [S.E_apply]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (ideal_piR h hJ κ hx)
  by_cases hl : ∀ x ∈ J, S.l x = 0
  · intro x hx
    refine S.mem_I.2 fun j => hl _ ?_
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hE _ ih
  · exfalso
    push Not at hl
    obtain ⟨x0, hx0, hl0⟩ := hl
    set x := (S.l x0)⁻¹ • x0
    have hx : x ∈ J := J.smul_mem _ hx0
    have hlx : S.l x = 1 := by simp [x, hl0]
    have hR : R μ x = S.E + S.N x := by
      ext v; simp [S.lem_form_A v x, hlx]
    have hu : IsUnit (R μ x) := by
      rw [hR]
      exact (S.lem_form_B_nil x).isUnit_add_left_of_commute
        ⟨⟨S.E, S.Einv, S.lem_form_C.1, S.lem_form_C.2.1⟩, rfl⟩ (S.lem_form_B_comm x x).2.symm
    apply hne
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := (Module.End.isUnit_iff _).1 hu |>.2 v
    exact (hJ u x hx).1 |> fun _ => (hJ u x hx).2 |> fun h' => by simpa using (hJ u x hx).1

/-- `prop:I` (C): `𝔄/𝓘` is a simple `δ`-Novikov algebra whose right multiplications are
`R̄_y = λ(y) Ē`, where `Ē` is diagonalizable (`𝔄/𝓘` is spanned by its eigenvectors, the images of the
`𝔄_κ`, with eigenvalues `κ(z₀)`) -/
theorem prop_I_C [CharZero K] :
    let μ' := quotMult μ S.I S.prop_I_A_ideal
    IsDNov δ μ' ∧ IsSimple μ' ∧
    (∀ x y, μ' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      S.l y • Submodule.Quotient.mk (S.E x)) ∧
    (∀ κ x, x ∈ rsD μ κ → (Submodule.Quotient.mk (S.E x) : V ⧸ S.I) = κ S.z0 • Submodule.Quotient.mk x) ∧
    (⨆ κ, (rsD μ κ).map S.I.mkQ = ⊤) := by
  intro μ'
  have hmulq : ∀ x y, μ' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      S.l y • Submodule.Quotient.mk (S.E x) := by
    intro x y
    simp only [μ', quotMult_mk, S.lem_form_A x y, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 (S.N_mem_I y x), add_zero]
  have hEinv : ∀ x ∈ S.I, S.Einv x ∈ S.I := fun x hx => by
    simp only [Einv, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (ideal_piR h S.prop_I_A_ideal κ hx)
  refine ⟨isDNov_quot _ _ h, ⟨fun h0 => ?_, fun J hJ => ?_⟩, hmulq, fun κ x hx => ?_, ?_⟩
  · have := hmulq S.z0 S.z0
    rw [h0, S.hz0, one_smul] at this
    have hE : S.E S.z0 ∈ S.I := (Submodule.Quotient.mk_eq_zero _).1 (by rw [← this]; rfl)
    have : S.z0 ∈ S.I := by
      have := hEinv _ hE
      rwa [← Module.End.mul_apply, S.lem_form_C.2.1, Module.End.one_apply] at this
    have := S.l_of_mem_I this
    rw [S.hz0] at this; exact one_ne_zero this
  · obtain ⟨hJ', hIJ⟩ := ideal_comap_quot S.I S.prop_I_A_ideal hJ
    by_cases htop : J.comap S.I.mkQ = ⊤
    · right
      refine eq_top_iff.2 fun v _ => ?_
      induction v using Submodule.Quotient.induction_on with
      | H v => have : v ∈ J.comap S.I.mkQ := htop ▸ Submodule.mem_top; exact this
    · left
      have hle := S.prop_I_B hJ' htop
      refine eq_bot_iff.2 fun v hv => ?_
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact hle hv
  · rw [S.E_apply_of_mem hx, Submodule.Quotient.mk_smul]
  · rw [eq_top_iff]
    intro v _
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      have hv : v ∈ ⨆ κ, rsD μ κ := (root_decompD (RComm.of_dnov h)).1 ▸ Submodule.mem_top
      have := Submodule.mem_map_of_mem (f := S.I.mkQ) hv
      rw [Submodule.map_iSup] at this
      exact this

end KeySet

end DNov
