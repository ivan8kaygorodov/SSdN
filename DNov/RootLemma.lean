import DNov.Decomp

/-!
# §1.3: `lem:root` and `cor:roots` (A)–(C)

`𝔄` is a finite-dimensional `δ`-Novikov algebra over an algebraically closed field; `π_κ` is the
projection onto `𝔄_κ` of the root decomposition (`piR`).
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  {δ : K} {μ : Mult K V}

/-- the projection `π_κ` -/
noncomputable def piR (h : IsDNov δ μ) (κ : Module.Dual K V) : V →ₗ[K] V :=
  open Classical in
  proj (p := rsD μ) (root_decompD (RComm.of_dnov h)).2 (root_decompD (RComm.of_dnov h)).1 κ

variable (h : IsDNov δ μ)

lemma piR_comm (κ : Module.Dual K V) (v z : V) : piR h κ (μ v z) = μ (piR h κ v) z := by
  classical
  exact proj_comm (p := rsD μ) _ _ (R μ z) (fun i v hv => rs_invariant (RComm.of_dnov h) i z hv) κ v

lemma piR_ne {κ l : Module.Dual K V} (hne : κ ≠ l) {v : V} (hv : v ∈ rs μ l) : piR h κ v = 0 := by
  classical
  exact proj_ne (p := rsD μ) _ _ hne hv

lemma piR_mem (κ : Module.Dual K V) (v : V) : piR h κ v ∈ rs μ κ := by
  classical
  exact proj_mem (p := rsD μ) _ _ κ v

lemma mem_of_piR {l : Module.Dual K V} {v : V} (hv : ∀ κ, κ ≠ l → piR h κ v = 0) : v ∈ rs μ l := by
  classical
  exact mem_of_proj (p := rsD μ) _ _ hv

lemma mem_iSup_of_piR (S : Set (Module.Dual K V)) {v : V} (hv : ∀ κ, κ ∉ S → piR h κ v = 0) :
    v ∈ ⨆ κ ∈ S, rsD μ κ := by
  classical
  exact mem_iSup_of_proj (p := rsD μ) _ _ S hv

lemma rs_sub_smul_mem (hR : RComm μ) {l : Module.Dual K V} {x : V} (hx : x ∈ rs μ l) (z : V) (k : ℕ) :
    ((R μ z - l z • (1 : End K V)) ^ k) x ∈ rs μ l := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply]
    exact Submodule.sub_mem _ (rs_invariant hR l z ih) (Submodule.smul_mem _ _ ih)

/-- Lemma `lem:root` -/
theorem lem_root {l κ : Module.Dual K V} (h1 : κ ≠ l) (h2 : l ≠ δ • κ) (y : V) {x : V}
    (hx : x ∈ rs μ l) : piR h κ (μ y x) = 0 := by
  -- the one-step identity
  have step : ∀ z x', x' ∈ rs μ l →
      ((δ • R μ z - l z • (1 : End K V)) (piR h κ (μ y x'))) =
        piR h κ (μ y ((R μ z - l z • (1 : End K V)) x')) := by
    intro z x' hx'
    have hid : δ • μ (μ y x') z - l z • μ y x' =
        (δ • μ (μ x' y) z - μ x' (μ y z)) + μ y (μ x' z - l z • x') := by
      have := h.1 x' y z
      simp only [map_sub, map_smul]
      linear_combination (norm := module) -this
    have hin : δ • μ (μ x' y) z - μ x' (μ y z) ∈ rs μ l :=
      Submodule.sub_mem _ (Submodule.smul_mem _ _ (rs_invariant (RComm.of_dnov h) l z
        (rs_invariant (RComm.of_dnov h) l y hx'))) (rs_invariant (RComm.of_dnov h) l _ hx')
    have := congrArg (piR h κ) hid
    rw [map_add, piR_ne h h1 hin, zero_add, map_sub, map_smul, map_smul, piR_comm] at this
    simpa [LinearMap.sub_apply, LinearMap.smul_apply] using this
  have iter : ∀ z (k : ℕ), ((δ • R μ z - l z • (1 : End K V)) ^ k) (piR h κ (μ y x)) =
      piR h κ (μ y (((R μ z - l z • (1 : End K V)) ^ k) x)) := by
    intro z k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, step z _ (rs_sub_smul_mem (RComm.of_dnov h) hx z k), pow_succ',
        Module.End.mul_apply]
  -- choose `z` with `δ κ(z) ≠ λ(z)`
  obtain ⟨z, hz⟩ : ∃ z, l z ≠ δ * κ z := by
    by_contra hc
    push Not at hc
    exact h2 (LinearMap.ext fun z => by simpa using hc z)
  obtain ⟨k, hk⟩ := (mem_rs.1 hx) z
  have hA := iter z k
  rw [hk, map_zero, map_zero] at hA
  by_contra hv
  obtain ⟨m, hm⟩ := (mem_rs.1 (piR_mem h κ (μ y x))) z
  apply hz
  refine eig_unique hv ((mem_maxGenEigenspace _ _ _).2 ⟨k, hA⟩)
    ((mem_maxGenEigenspace _ _ _).2 ⟨m, ?_⟩)
  have e : δ • R μ z - (δ * κ z) • (1 : End K V) = δ • (R μ z - κ z • (1 : End K V)) := by module
  rw [e, smul_pow, LinearMap.smul_apply, hm, smul_zero]

/-- `cor:roots` (A): for `δ = 1` every root subspace is an ideal -/
theorem cor_roots_A (h : IsDNov (1 : K) μ) (l : Module.Dual K V) : IsIdeal μ (rs μ l) := by
  intro y x hx
  refine ⟨mem_of_piR h fun κ hκ => lem_root h hκ (by simpa using Ne.symm hκ) y hx,
    rs_invariant (RComm.of_dnov h) l y hx⟩

/-- `cor:roots` (B): for `δ = 0` every root subspace with `λ ≠ 0` is an ideal -/
theorem cor_roots_B (h : IsDNov (0 : K) μ) {l : Module.Dual K V} (hl : l ≠ 0) :
    IsIdeal μ (rs μ l) := by
  intro y x hx
  refine ⟨mem_of_piR h fun κ hκ => lem_root h hκ (by simpa using hl) y hx,
    rs_invariant (RComm.of_dnov h) l y hx⟩

include h in
/-- `cor:roots` (C): for `δ ≠ 0`, `∑_{k ≥ 0} 𝔄_{δ^{-k} λ}` is an ideal -/
theorem cor_roots_C (hδ : δ ≠ 0) (l : Module.Dual K V) :
    IsIdeal μ (⨆ κ ∈ Set.range (fun k : ℕ => (δ⁻¹) ^ k • l), rsD μ κ) := by
  set S := Set.range (fun k : ℕ => (δ⁻¹) ^ k • l)
  have hsub : ∀ κ ∈ S, rsD μ κ ≤ ⨆ κ ∈ S, rsD μ κ := fun κ hκ => le_biSup (rsD μ) hκ
  -- generators
  have hgen : ∀ κ0 ∈ S, ∀ x ∈ rs μ κ0, ∀ y,
      μ y x ∈ ⨆ κ ∈ S, rsD μ κ ∧ μ x y ∈ ⨆ κ ∈ S, rsD μ κ := by
    rintro κ0 ⟨j, rfl⟩ x hx y
    refine ⟨mem_iSup_of_piR h S fun κ hκ => ?_, hsub _ ⟨j, rfl⟩ (rs_invariant (RComm.of_dnov h) _ y hx)⟩
    have h1 : κ ≠ (δ⁻¹) ^ j • l := fun e => hκ ⟨j, e.symm⟩
    have h2 : (δ⁻¹) ^ j • l ≠ δ • κ := by
      intro e
      apply hκ
      refine ⟨j + 1, ?_⟩
      show (δ⁻¹) ^ (j + 1) • l = κ
      have : κ = δ⁻¹ • (δ⁻¹) ^ j • l := by rw [e, smul_smul, inv_mul_cancel₀ hδ, one_smul]
      rw [this, smul_smul, pow_succ']
    exact lem_root h h1 h2 y hx
  intro y x hx
  induction hx using Submodule.iSup_induction' with
  | mem κ x hx =>
    by_cases hκ : κ ∈ S
    · rw [iSup_pos hκ] at hx
      exact hgen κ hκ x hx y
    · rw [iSup_neg hκ, Submodule.mem_bot] at hx
      subst hx; simp
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩

end DNov
