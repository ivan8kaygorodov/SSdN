import DNov.SAlg
import DNov.QuotAlg

/-!
# §2.2: Proposition `prop:sI` (the key lemma for superalgebras)

Setting: `δ ∉ {0,1}`, `𝔄` a finite-dimensional `δ`-Novikov superalgebra, roots taken on `𝔄₀`, a
nonzero root `λ` with all roots of the form `δ^{-k}λ`, `z₀ ∈ 𝔄₀` with `λ(z₀) = 1`. `λ` is extended
by `0` on `𝔄₁` (`lext`); `E = ∑ κ(z₀) π_κ`, `N_y = R_y − λ(y) E`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}

/-- the roots `Λ(𝔄) ⊆ 𝔄₀*` -/
noncomputable def sroots (h : IsDNovSuper δ G) : Finset (Module.Dual K (G.part 0)) :=
  (prs_decomp (pcomm_even h)).2.2.toFinset

variable (h : IsDNovSuper δ G)

lemma mem_sroots {κ : Module.Dual K (G.part 0)} : κ ∈ sroots h ↔ prsD μ (G.part 0) κ ≠ ⊥ := by
  simp [sroots]

lemma mem_prsD_eq_zero {κ : Module.Dual K (G.part 0)} (hκ : κ ∉ sroots h) {x : V}
    (hx : x ∈ prsD μ (G.part 0) κ) : x = 0 := by
  rw [mem_sroots, not_not] at hκ; rw [hκ] at hx; simpa using hx

lemma piS_eq_zero_of_not_root {κ : Module.Dual K (G.part 0)} (hκ : κ ∉ sroots h) (x : V) :
    piS h κ x = 0 := mem_prsD_eq_zero h hκ (piS_mem h κ x)

open Classical in
lemma piS_of_mem {κ l : Module.Dual K (G.part 0)} {x : V} (hx : x ∈ prsD μ (G.part 0) l) :
    piS h κ x = if κ = l then x else 0 := by
  classical
  unfold piS
  rw [proj_of_mem _ _ hx]

lemma sum_piS (x : V) : x = ∑ κ ∈ sroots h, piS h κ x := by
  classical
  have hs := sum_proj (p := prsD μ (G.part 0)) (prs_decomp (pcomm_even h)).2.1
    (prs_decomp (pcomm_even h)).1 x
  conv_lhs => rw [hs]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ ?_
  · intro κ hκ
    by_contra hn
    rw [DFinsupp.mem_support_iff] at hκ
    exact hκ (Subtype.ext (piS_eq_zero_of_not_root h hn x))
  · intro κ hκ
    have : κ ∉ ((decompEquiv _ _).symm x).support := (Finset.mem_sdiff.1 hκ).2
    rw [DFinsupp.notMem_support_iff] at this
    unfold piS; rw [proj_apply, this]; rfl
  · intros; rfl

/-- the projections preserve the parity -/
lemma piS_part (κ : Module.Dual K (G.part 0)) {i : ZMod 2} {x : V} (hx : x ∈ G.part i) :
    piS h κ x ∈ G.part i := by
  classical
  -- components of `π_κ x` of the other parity
  have hdec : ∀ ν, ∃ a ∈ G.part i, ∃ b ∈ G.part (i + 1), a + b = piS h ν x ∧
      a ∈ prsD μ (G.part 0) ν ∧ b ∈ prsD μ (G.part 0) ν := by
    intro ν
    obtain ⟨v0, h0, v1, h1, hv⟩ := G.exists_decomp (piS h ν x)
    obtain ⟨hv0, hv1⟩ := prs_graded h (piS_mem h ν x) h0 h1 hv
    rcases Grading.part_cases i with rfl | rfl
    · exact ⟨v0, h0, v1, by simpa using h1, hv, hv0, hv1⟩
    · exact ⟨v1, h1, v0, by simpa [show (1 + 1 : ZMod 2) = 0 from rfl] using h0,
        by rw [add_comm]; exact hv, hv1, hv0⟩
  choose a ha b hb hab hal hbl using hdec
  have hsum : ∑ ν ∈ sroots h, b ν = x - ∑ ν ∈ sroots h, a ν := by
    conv_rhs => rw [sum_piS h x]
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ν _ => by rw [add_comm, hab]
  have hB : ∑ ν ∈ sroots h, b ν = 0 := by
    have m1 : ∑ ν ∈ sroots h, b ν ∈ G.part (i + 1) := Submodule.sum_mem _ fun ν _ => hb ν
    have m2 : ∑ ν ∈ sroots h, b ν ∈ G.part i := hsum ▸ Submodule.sub_mem _ hx
      (Submodule.sum_mem _ fun ν _ => ha ν)
    exact G.mem_both m2 m1
  by_cases hκ : κ ∈ sroots h
  · have hbκ : b κ = 0 := by
      have := congrArg (piS h κ) hB
      rw [map_sum, map_zero, Finset.sum_eq_single κ] at this
      · rwa [piS_of_mem h (hbl κ), if_pos rfl] at this
      · intro ν _ hν; rw [piS_of_mem h (hbl ν), if_neg (Ne.symm hν)]
      · intro hn; exact absurd hκ hn
    rw [← hab κ, hbκ, add_zero]; exact ha κ
  · rw [piS_eq_zero_of_not_root h hκ]; exact Submodule.zero_mem _

/-- the standing assumptions of `prop:sI` -/
structure SKeySet (h : IsDNovSuper δ G) where
  l : Module.Dual K (G.part 0)
  z0 : G.part 0
  hδ0 : δ ≠ 0
  hδ1 : δ ≠ 1
  hl : prsD μ (G.part 0) l ≠ ⊥
  hz0 : l z0 = 1
  hΛ : ∀ κ ∈ sroots h, ∃ k : ℕ, κ = (δ⁻¹) ^ k • l

namespace SKeySet

variable {h} (S : SKeySet h)

/-- `λ` extended by zero on `𝔄₁` -/
noncomputable def lt : Module.Dual K V := lext G S.l

lemma lt_z0 : S.lt (S.z0 : V) = 1 := by rw [lt, lext_even, S.hz0]

lemma root_eq {κ : Module.Dual K (G.part 0)} (hκ : κ ∈ sroots h) : κ = κ S.z0 • S.l := by
  obtain ⟨k, rfl⟩ := S.hΛ κ hκ
  simp [S.hz0]

lemma root_z0_ne {κ : Module.Dual K (G.part 0)} (hκ : κ ∈ sroots h) : κ S.z0 ≠ 0 := by
  obtain ⟨k, rfl⟩ := S.hΛ κ hκ
  simp [S.hz0, S.hδ0]

noncomputable def E : End K V := ∑ κ ∈ sroots h, κ S.z0 • piS h κ

noncomputable def N (y : V) : End K V := R μ y - S.lt y • S.E

lemma E_apply (x : V) : S.E x = ∑ κ ∈ sroots h, κ S.z0 • piS h κ x := by
  simp [E, LinearMap.sum_apply]

lemma E_apply_of_mem {κ : Module.Dual K (G.part 0)} {x : V} (hx : x ∈ prsD μ (G.part 0) κ) :
    S.E x = κ S.z0 • x := by
  classical
  rw [E_apply]
  by_cases hκ : κ ∈ sroots h
  · rw [Finset.sum_eq_single κ]
    · simp [piS_of_mem h hx]
    · intro b _ hb; simp [piS_of_mem h hx, hb]
    · intro hn; exact absurd hκ hn
  · rw [mem_prsD_eq_zero h hκ hx]; simp

lemma E_mul (x y : V) : S.E (μ x y) = μ (S.E x) y := by
  rw [E_apply, E_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [piS_comm, map_smul, LinearMap.smul_apply]

lemma E_comm_R (y : V) : Commute S.E (R μ y) :=
  LinearMap.ext fun x => by simp [Module.End.mul_apply, E_mul]

lemma E_part {i : ZMod 2} {x : V} (hx : x ∈ G.part i) : S.E x ∈ G.part i := by
  rw [E_apply]
  exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (piS_part h κ hx)

lemma N_comm_E (y : V) : Commute S.E (S.N y) :=
  (S.E_comm_R y).sub_right ((Commute.refl _).smul_right _)

lemma lem_form_A (x y : V) : μ x y = S.lt y • S.E x + S.N y x := by simp [N]

/-- the nilpotent operators `N_p`, `p` even -/
lemma N_even_nil (p : G.part 0) : IsNilpotent (S.N p) := by
  let k := ∑ κ ∈ sroots h, maxGenEigenspaceIndex (R μ p) (κ p)
  have hNp : ∀ κ ∈ sroots h, ∀ (j : ℕ), ∀ x ∈ prsD μ (G.part 0) κ,
      ((S.N p) ^ j) x = ((R μ p - κ p • (1 : End K V)) ^ j) x := by
    intro κ hκ j
    induction j with
    | zero => intros; simp
    | succ j ih =>
      intro x hx
      have hNx : S.N p x = μ x p - κ p • x := by
        rw [N, LinearMap.sub_apply, LinearMap.smul_apply, E_apply_of_mem S hx, R_apply, smul_smul,
          lt, lext_even]
        congr 2
        conv_rhs => rw [S.root_eq hκ]
        simp [mul_comm]
      have hmem : S.N p x ∈ prsD μ (G.part 0) κ := by
        rw [hNx]
        exact Submodule.sub_mem _ (prs_invariant (pcomm_even h) κ p hx) (Submodule.smul_mem _ _ hx)
      rw [pow_succ, Module.End.mul_apply, ih _ hmem, hNx, pow_succ, Module.End.mul_apply]
      simp
  refine ⟨k, LinearMap.ext fun x => ?_⟩
  rw [sum_piS h x, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  rw [hNp κ hκ k _ (piS_mem h κ x)]
  have hle : maxGenEigenspaceIndex (R μ p) (κ p) ≤ k := by
    classical
    exact Finset.single_le_sum (f := fun κ : Module.Dual K (G.part 0) => maxGenEigenspaceIndex (R μ p) (κ p))
      (fun _ _ => Nat.zero_le _) hκ
  exact pow_apply_eq_zero_of_le (pow_sub_index_eq_zero _ _ ((Submodule.mem_iInf _).1 (piS_mem h κ x) p)) hle

/-- `N_y` is nilpotent for every `y` -/
theorem N_nil (y : V) : IsNilpotent (S.N y) := by
  obtain ⟨y0, h0, y1, h1, rfl⟩ := G.exists_decomp y
  have e : S.N (y0 + y1) = S.N y0 + R μ y1 := by
    simp [N, R_add, lt, lext_odd S.l h1, add_smul]; abel
  rw [e]
  have hn0 := S.N_even_nil ⟨y0, h0⟩
  have hn1 : IsNilpotent (R μ y1) := ⟨2, by rw [pow_two, odd_sq h h1]⟩
  refine Commute.isNilpotent_add ?_ hn0 hn1
  exact (Commute.sub_left (pcomm_even h y0 h0 y1) ((S.E_comm_R y1).smul_left _))

/-- `M = N_{z₀}` commutes with all `N_x` -/
lemma M_comm_N (x : V) : Commute (S.N S.z0) (S.N x) := by
  unfold N
  have h1 : Commute (R μ S.z0) (R μ x) := pcomm_even h _ S.z0.2 x
  have h2 : Commute (R μ S.z0) S.E := (S.E_comm_R _).symm
  have h3 : Commute S.E (R μ x) := S.E_comm_R x
  exact (h1.sub_right (h2.smul_right _)).sub_left
    ((h3.sub_right ((Commute.refl S.E).smul_right _)).smul_left _)

noncomputable def Einv : End K V := ∑ κ ∈ sroots h, (κ S.z0)⁻¹ • piS h κ

lemma E_inv : S.E * S.Einv = 1 ∧ S.Einv * S.E = 1 := by
  have key : ∀ (a b : Module.Dual K (G.part 0) → K), (∀ κ ∈ sroots h, a κ * b κ = 1) →
      (∑ κ ∈ sroots h, a κ • piS h κ) * (∑ κ ∈ sroots h, b κ • piS h κ) = 1 := by
    intro a b hab
    refine LinearMap.ext fun x => ?_
    rw [Module.End.mul_apply, Module.End.one_apply]
    conv_rhs => rw [sum_piS h x]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_sum, Finset.sum_eq_single κ]
    · rw [LinearMap.smul_apply, map_smul, piS_of_mem h (piS_mem h κ x), if_pos rfl, smul_smul,
        hab κ hκ, one_smul]
    · intro b' _ hb'
      rw [LinearMap.smul_apply, map_smul, piS_of_mem h (piS_mem h b' x), if_neg (Ne.symm hb'),
        smul_zero]
    · intro hn; exact absurd hκ hn
  exact ⟨key _ _ fun κ hκ => mul_inv_cancel₀ (S.root_z0_ne hκ),
    key _ _ fun κ hκ => inv_mul_cancel₀ (S.root_z0_ne hκ)⟩

noncomputable def ρ (y : V) : K := S.lt (μ y S.z0)

noncomputable def θ (y : V) : K := S.lt (S.N S.z0 y)

lemma kill {v : V} (hv : v ∈ prsD μ (G.part 0) S.l) (h0 : δ • μ v S.z0 - v = 0) : v = 0 := by
  by_contra hv0
  obtain ⟨k, hk⟩ := (mem_prs.1 hv) S.z0
  rw [S.hz0] at hk
  apply S.hδ1
  refine (eig_unique (f := δ • R μ S.z0) hv0 ((mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩)
    ((mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩))
  · have e : δ • R μ S.z0 - δ • (1 : End K V) = δ • (R μ S.z0 - (1 : K) • (1 : End K V)) := by module
    rw [e, smul_pow, LinearMap.smul_apply, hk, smul_zero]
  · simpa using h0

/-- Lemma `lem:rho` for superalgebras -/
theorem lem_rho (y z : V) : S.lt (μ y z) = S.lt z * S.ρ y := by
  obtain ⟨w, hw, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h S.l S.hl
  have hwe' : ∀ x, μ w x = S.lt x • w := hwe
  have hπw : piS h S.l w = w := by rw [piS_of_mem h hw, if_pos rfl]
  have hdz : (δ - 1) ≠ 0 := sub_ne_zero.2 S.hδ1
  have hom : ∀ j k y z, y ∈ G.part j → z ∈ G.part k → S.lt (μ y z) = S.lt z * S.ρ y := by
    intro j k y z hy hz
    set sg := sgn (K := K) iw j
    have hsg : sg * sg = 1 := sgn_sq iw j
    let c : V → K := fun z => δ * S.lt y * S.lt z - S.lt (μ y z)
    have hstar : ∀ k z, z ∈ G.part k → δ • μ (μ y w) z - S.lt z • μ y w = (sg * c z) • w := by
      intro k z hz
      have := h.1 iw j k w y z hiw hy hz
      rw [hwe' y, map_smul, LinearMap.smul_apply, hwe' (μ y z), hwe' z, map_smul] at this
      have e2 : (c z) • w = sg • (δ • μ (μ y w) z - S.lt z • μ y w) := by
        simp only [c, sub_smul, mul_smul]; rw [← this]; try module
      rw [mul_smul, e2, smul_smul, hsg, one_smul]
    set u := piS h S.l (μ y w)
    have hu : ∀ k z, z ∈ G.part k → δ • μ u z - S.lt z • u = (sg * c z) • w := by
      intro k z hz
      have := congrArg (piS h S.l) (hstar k z hz)
      rwa [map_sub, map_smul, map_smul, map_smul, piS_comm, hπw] at this
    set a := (δ - 1)⁻¹ * (sg * c S.z0) with ha
    have hca : sg * c S.z0 = (δ - 1) * a := by rw [ha]; field_simp
    have huw : u = a • w := by
      have hv := S.kill (v := u - a • w)
        (Submodule.sub_mem _ (piS_mem h S.l _) (Submodule.smul_mem _ _ hw)) (by
          have h1 := hu 0 S.z0 S.z0.2
          rw [S.lt_z0, one_smul, hca] at h1
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hwe', S.lt_z0,
            one_smul]
          linear_combination (norm := module) h1)
      exact sub_eq_zero.1 hv
    have h1 := hu k z hz
    rw [huw, map_smul, LinearMap.smul_apply, hwe'] at h1
    have h2 : (δ * (a * S.lt z) - S.lt z * a - sg * c z) • w = 0 := by
      linear_combination (norm := module) h1
    have h3 := (smul_eq_zero.1 h2).resolve_right hw0
    have h4 : sg * c z = S.lt z * (sg * c S.z0) := by rw [hca]; linear_combination -h3
    have h5 : c z = S.lt z * c S.z0 := by
      have := congrArg (fun t => sg * t) h4
      simp only [← mul_assoc, hsg, one_mul] at this
      rw [this]; linear_combination (S.lt z * c S.z0) * hsg
    simp only [c, S.lt_z0, mul_one] at h5
    simp only [ρ]
    linear_combination -h5
  -- extend bilinearly
  revert y
  refine G.induction (fun j y hy => ?_) (fun a b ha hb => ?_)
  · revert z
    refine G.induction (fun k z hz => hom j k y z hy hz) (fun a b ha hb => ?_)
    simp only [map_add, ha, hb, add_mul]
  · simp only [map_add, LinearMap.add_apply, ha, hb, ρ, mul_add]

lemma l_N' (z y : V) : S.lt (S.N z y) = S.lt z * S.θ y := by
  have hθ : S.θ y = S.ρ y - S.lt (S.E y) := by
    simp only [θ, N, LinearMap.sub_apply, LinearMap.smul_apply, R_apply, map_sub, map_smul,
      smul_eq_mul, S.lem_rho y S.z0, S.lt_z0, one_mul]
  simp only [N, LinearMap.sub_apply, LinearMap.smul_apply, R_apply, map_sub, map_smul, smul_eq_mul,
    S.lem_rho y z, hθ]
  ring


lemma θ_eq (y : V) : S.θ y = S.ρ y - S.lt (S.E y) := by
  simp only [θ, N, LinearMap.sub_apply, LinearMap.smul_apply, R_apply, map_sub, map_smul,
    smul_eq_mul, S.lem_rho y S.z0, S.lt_z0, one_mul]

lemma E_comm_N (y : V) (x : V) : S.E (S.N y x) = S.N y (S.E x) := by
  rw [← Module.End.mul_apply, (S.N_comm_E y).eq, Module.End.mul_apply]

lemma N_comm_N (y : V) (x : V) : S.N S.z0 (S.N y x) = S.N y (S.N S.z0 x) := by
  rw [← Module.End.mul_apply, (S.M_comm_N y).eq, Module.End.mul_apply]

theorem lem_key (z x : V) : S.lt (S.N z x) = 0 := by
  -- Step 1
  have step1 : ∀ x, S.ρ (μ x S.z0) = S.ρ (μ S.z0 x) := by
    intro x
    revert x
    refine G.induction (fun i x hx => ?_) (fun a b ha hb => by simp only [map_add, LinearMap.add_apply, ρ] at *; rw [ha, hb])
    have := congrArg S.lt (h.1 i 0 0 x S.z0 S.z0 hx S.z0.2 S.z0.2)
    rw [sgn_zero_right, one_smul] at this
    simp only [map_sub, map_smul, smul_eq_mul] at this
    rw [S.lem_rho x (μ S.z0 S.z0), S.lem_rho (S.z0 : V) (μ x S.z0)] at this
    simp only [ρ] at this ⊢
    have : δ * (S.lt (μ (μ x S.z0) S.z0) - S.lt (μ (μ S.z0 x) S.z0)) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left S.hδ0)
  set M := S.N S.z0
  have ρ_split : ∀ u, S.ρ u = S.lt (S.E u) + S.θ u := fun u => by rw [θ_eq]; ring
  -- Step 2: (eq:lin)
  set c := S.ρ (S.E S.z0) + S.θ (S.E S.z0) + S.θ (M S.z0)
  have hlin : ∀ x, S.lt (S.E (S.E x)) + 2 * S.θ (S.E x) + S.θ (M x) = c * S.lt x := by
    intro x
    have h1 : μ x S.z0 = S.E x + M x := by rw [S.lem_form_A x S.z0, S.lt_z0, one_smul]
    have h2 : μ S.z0 x = S.lt x • S.E S.z0 + S.N x S.z0 := S.lem_form_A S.z0 x
    have e1 : S.ρ (μ x S.z0) = S.lt (S.E (S.E x)) + 2 * S.θ (S.E x) + S.θ (M x) := by
      rw [ρ_split, h1]
      simp only [θ, map_add]
      rw [E_comm_N]; ring
    have e2 : S.ρ (μ S.z0 x) = S.lt x * c := by
      rw [ρ_split, h2]
      simp only [θ, map_add, map_smul, smul_eq_mul]
      rw [E_comm_N, S.l_N', N_comm_N, S.l_N']
      simp only [c, ρ_split (S.E S.z0), θ, S.lt_z0]
      rw [S.l_N' x]; simp only [θ]; ring
    rw [← e1, step1, e2, mul_comm]
  -- Step 3: the recurrence for `f k x = λ(M^k x)`
  let f : ℕ → V → K := fun k x => S.lt ((M ^ k) x)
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
  obtain ⟨m, hm⟩ := S.N_nil S.z0
  have hf0 : ∀ k, m ≤ k → ∀ x, f k x = 0 := by
    intro k hk x
    simp only [f]
    rw [show M ^ k = M ^ (k - m) * M ^ m by rw [← pow_add, Nat.sub_add_cancel hk], hm, mul_zero]
    simp
  have hdec : ∀ k, (∀ x, f k (S.E (S.E x) - c • x) = 0) →
      (∀ x, S.E (S.E x) = c • x → f k (S.E x) = 0) → ∀ x, f k x = 0 := by
    intro k h1 h2 x
    rw [sum_piS h x]
    simp only [f, map_sum]
    refine Finset.sum_eq_zero fun κ hκ => ?_
    set v := piS h κ x
    have hv : v ∈ prsD μ (G.part 0) κ := piS_mem h κ x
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
        have h2 : (2 : K) * S.lt ((M ^ k) (S.E x)) = 0 := by linear_combination this
        exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hθ : ∀ x, S.θ x = 0 := fun x => by
    have := hall m 1 (by omega) le_rfl x
    simpa [f, θ] using this
  rw [S.l_N', hθ, mul_zero]

/-- `𝓘 = {x : λ(E^j x) = 0 ∀ j}` -/
noncomputable def I : Submodule K V := ⨅ j : ℕ, LinearMap.ker (S.lt ∘ₗ (S.E ^ j))

lemma mem_I {x : V} : x ∈ S.I ↔ ∀ j : ℕ, S.lt ((S.E ^ j) x) = 0 := by simp [I]

lemma E_pow_N (j : ℕ) (y x : V) : (S.E ^ j) (S.N y x) = S.N y ((S.E ^ j) x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih => simp only [pow_succ', Module.End.mul_apply]; rw [ih, E_comm_N]

lemma N_mem_I (y x : V) : S.N y x ∈ S.I :=
  S.mem_I.2 fun j => by rw [E_pow_N, S.lem_key]

lemma E_mem_I {x : V} (hx : x ∈ S.I) : S.E x ∈ S.I :=
  S.mem_I.2 fun j => by rw [← Module.End.mul_apply, ← pow_succ]; exact S.mem_I.1 hx (j + 1)

lemma lt_of_mem_I {x : V} (hx : x ∈ S.I) : S.lt x = 0 := by simpa using S.mem_I.1 hx 0

lemma E_pow_part (j : ℕ) {i : ZMod 2} {x : V} (hx : x ∈ G.part i) : (S.E ^ j) x ∈ G.part i := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact S.E_part ih

/-- `𝔄₁ ⊆ 𝓘` -/
lemma odd_mem_I {x : V} (hx : x ∈ G.part 1) : x ∈ S.I :=
  S.mem_I.2 fun j => by rw [lt, lext_odd S.l (S.E_pow_part j hx)]

/-- `prop:sI` (A): `𝓘` is a graded ideal, `𝔄₁ ⊆ 𝓘`, `N_y(𝔄) ⊆ 𝓘` -/
theorem prop_sI_A : IsGradedIdeal G S.I ∧ (∀ x ∈ G.part 1, x ∈ S.I) ∧ ∀ y x, S.N y x ∈ S.I := by
  refine ⟨⟨fun y x hx => ⟨?_, ?_⟩, ?_⟩, fun x hx => S.odd_mem_I hx, S.N_mem_I⟩
  · rw [S.lem_form_A y x, S.lt_of_mem_I hx, zero_smul, zero_add]; exact S.N_mem_I x y
  · rw [S.lem_form_A x y]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (S.E_mem_I hx)) (S.N_mem_I y x)
  · refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
    have hx1 : x1 ∈ S.I := S.odd_mem_I h1
    have hx0 : x0 ∈ S.I := by simpa using S.I.sub_mem hx hx1
    exact Submodule.add_mem_sup ⟨hx0, h0⟩ ⟨hx1, h1⟩

lemma I_ideal : IsIdeal μ S.I := S.prop_sI_A.1.1

lemma I_closed : ∀ x ∈ S.I, ∀ y ∈ S.I, μ x y ∈ S.I := fun x hx y _ => (S.I_ideal y x hx).2

/-- `prop:sI` (A): `𝓘` is right nilpotent -/
theorem prop_sI_A_rnil : IsRightNil (subMult μ S.I S.I_closed) := by
  let I0 : Submodule K S.I := (G.part 0).comap S.I.subtype
  let I1 : Submodule K S.I := (G.part 1).comap S.I.subtype
  let b0 := Module.finBasis K I0
  let b1 := Module.finBasis K I1
  let bs : List S.I := (List.ofFn fun i => (b0 i : S.I)) ++ List.ofFn fun i => (b1 i : S.I)
  have hmem : ∀ a ∈ bs, ∃ i, (a : V) ∈ G.part i := by
    intro a ha
    simp only [bs, List.mem_append, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, (b0 i).2⟩
    · exact ⟨1, (b1 i).2⟩
  have hRcoe : ∀ (a : S.I) (k : ℕ) (w : S.I),
      ((((R (subMult μ S.I S.I_closed) a) ^ k) w : S.I) : V) = ((R μ a) ^ k) w := by
    intro a k
    induction k with
    | zero => intro w; simp
    | succ k ih => intro w; rw [pow_succ', Module.End.mul_apply, R_apply, subMult_coe, ih,
        pow_succ', Module.End.mul_apply, R_apply]
  refine rightNil_of_list bs ?_ (fun a ha c hc => ?_) (fun a ha => ?_)
  · rw [eq_top_iff]
    intro v _
    obtain ⟨v0, h0, v1, h1, hv⟩ := G.exists_decomp (v : V)
    have hv1I : v1 ∈ S.I := S.odd_mem_I h1
    have hv0I : v0 ∈ S.I := by rw [← add_sub_cancel_right v0 v1, hv]; exact S.I.sub_mem v.2 hv1I
    have e : v = ⟨v0, hv0I⟩ + ⟨v1, hv1I⟩ := Subtype.ext (by simp [hv])
    rw [e]
    refine Submodule.add_mem _ ?_ ?_
    · have : (⟨⟨v0, hv0I⟩, h0⟩ : I0) ∈ Submodule.span K (Set.range b0) := b0.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span I0.subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
    · have : (⟨⟨v1, hv1I⟩, h1⟩ : I1) ∈ Submodule.span K (Set.range b1) := b1.span_eq ▸ Submodule.mem_top
      have := Submodule.apply_mem_span_image_of_mem_span I1.subtype this
      refine Submodule.span_mono ?_ (by simpa [← Set.range_comp] using this)
      rintro _ ⟨i, rfl⟩; simp [bs, List.mem_ofFn]
  · obtain ⟨i, hi⟩ := hmem a ha
    obtain ⟨j, hj⟩ := hmem c hc
    refine ⟨sgn (K := K) j i, LinearMap.ext fun w => Subtype.ext ?_⟩
    have := congrArg (fun f : End K V => f w) (lem_sop h hj hi)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_smul, R_apply, subMult_coe]
    simpa [R_apply] using this
  · obtain ⟨i, hi⟩ := hmem a ha
    rcases Grading.part_cases i with rfl | rfl
    · obtain ⟨k, hk⟩ := S.N_nil a
      refine ⟨k, LinearMap.ext fun w => Subtype.ext ?_⟩
      rw [hRcoe]
      have hRN : R μ a = S.N a := by simp [N, S.lt_of_mem_I a.2]
      rw [hRN, hk]; rfl
    · refine ⟨2, LinearMap.ext fun w => Subtype.ext ?_⟩
      rw [hRcoe, pow_two, odd_sq h hi]; rfl

end SKeySet

/-- graded ideals are invariant under the projections `π_κ` -/
theorem ideal_piS {J : Submodule K V} (hJ : IsIdeal μ J) (κ : Module.Dual K (G.part 0)) {x : V}
    (hx : x ∈ J) : piS h κ x ∈ J := by
  let fJ : G.part 0 → End K J := fun y => (R μ y).restrict (fun w hw => (hJ y w hw).2)
  have hfJ : ∀ y (w : J), (fJ y w : V) = μ w y := fun _ _ => rfl
  have hcomm : ∀ y z, Commute (fJ y) (fJ z) := by
    intro y z; ext w
    have := congrArg (fun f : End K V => f w) ((pcomm_even h) y y.2 z)
    simp only [Module.End.mul_apply, R_apply] at this
    show (fJ y (fJ z w) : V) = fJ z (fJ y w)
    rw [hfJ, hfJ, hfJ, hfJ]; exact this
  have htop : ⨆ χ : G.part 0 → K, ⨅ y, (fJ y).maxGenEigenspace (χ y) = ⊤ :=
    iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute _
      (fun i j _ => hcomm i j) fun i => iSup_maxGenEigenspace_eq_top _
  have hxJ : (⟨x, hx⟩ : J) ∈ ⨆ χ : G.part 0 → K, ⨅ y, (fJ y).maxGenEigenspace (χ y) :=
    htop ▸ Submodule.mem_top
  suffices H : ∀ w : J, w ∈ (⨆ χ : G.part 0 → K, ⨅ y, (fJ y).maxGenEigenspace (χ y)) →
      piS h κ (w : V) ∈ J from H _ hxJ
  intro w hw
  induction hw using Submodule.iSup_induction' with
  | mem χ w hw =>
    have hw' : (w : V) ∈ prs μ (G.part 0) χ := by
      rw [mem_prs]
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
    · let l' := prs_toDual (pcomm_even h) hw' h0
      have hl' : (w : V) ∈ prsD μ (G.part 0) l' := hw'
      rw [piS_of_mem h hl']
      split_ifs
      · exact w.2
      · exact J.zero_mem
  | zero => simp
  | add a b _ _ ha hb => simpa using J.add_mem ha hb

namespace SKeySet

variable {h} (S : SKeySet h)

/-- `prop:sI` (B): every graded ideal different from `𝔄` is contained in `𝓘` -/
theorem prop_sI_B {J : Submodule K V} (hJ : IsGradedIdeal G J) (hne : J ≠ ⊤) : J ≤ S.I := by
  have hE : ∀ x ∈ J, S.E x ∈ J := fun x hx => by
    rw [S.E_apply]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (ideal_piS h hJ.1 κ hx)
  by_cases hl : ∀ x ∈ J, S.lt x = 0
  · intro x hx
    refine S.mem_I.2 fun j => hl _ ?_
    induction j with
    | zero => simpa using hx
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hE _ ih
  · exfalso
    push Not at hl
    obtain ⟨x0, hx0, hl0⟩ := hl
    -- an even element with `λ ≠ 0`
    have hdec : x0 ∈ J ⊓ G.part 0 ⊔ J ⊓ G.part 1 := hJ.2 ▸ hx0
    obtain ⟨a, ⟨haJ, ha0⟩, b, ⟨hbJ, hb1⟩, rfl⟩ := Submodule.mem_sup.1 hdec
    have hla : S.lt a ≠ 0 := by
      rw [map_add, lt, lext_odd S.l hb1, add_zero] at hl0; exact hl0
    set x := (S.lt a)⁻¹ • a
    have hx : x ∈ J := J.smul_mem _ haJ
    have hlx : S.lt x = 1 := by simp [x, hla]
    have hR : R μ x = S.E + S.N x := by ext v; simp [S.lem_form_A v x, hlx]
    have hu : IsUnit (R μ x) := by
      rw [hR]
      exact (S.N_nil x).isUnit_add_left_of_commute ⟨⟨S.E, S.Einv, S.E_inv.1, S.E_inv.2⟩, rfl⟩
        (S.N_comm_E x).symm
    apply hne
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨u, rfl⟩ := ((Module.End.isUnit_iff _).1 hu).2 v
    exact (hJ.1 u x hx).1


/-- `prop:sI` (C): `𝔄/𝓘` is a simple `δ`-Novikov algebra, with `x̄ ȳ = λ(y) Ē x̄` -/
theorem prop_sI_C :
    IsDNov δ (quotMult μ S.I S.I_ideal) ∧ IsSimple (quotMult μ S.I S.I_ideal) ∧
    ∀ x y, quotMult μ S.I S.I_ideal (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      S.lt y • Submodule.Quotient.mk (S.E x) := by
  set μ' := quotMult μ S.I S.I_ideal
  have hev : ∀ v : V, ∃ v0 ∈ G.part 0, (Submodule.Quotient.mk v : V ⧸ S.I) = Submodule.Quotient.mk v0 := by
    intro v
    obtain ⟨v0, h0, v1, h1, rfl⟩ := G.exists_decomp v
    refine ⟨v0, h0, ?_⟩
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 (S.odd_mem_I h1), add_zero]
  have hmulq : ∀ x y, μ' (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      S.lt y • Submodule.Quotient.mk (S.E x) := by
    intro x y
    simp only [μ', quotMult_mk, S.lem_form_A x y, Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero _).2 (S.N_mem_I y x), add_zero]
  have hEinv : ∀ x ∈ S.I, S.Einv x ∈ S.I := fun x hx => by
    simp only [Einv, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (ideal_piS h S.I_ideal κ hx)
  refine ⟨⟨fun x y z => ?_, fun x y z => ?_⟩, ⟨fun h0 => ?_, fun J hJ => ?_⟩, hmulq⟩
  · induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    induction z using Submodule.Quotient.induction_on with | H z =>
    obtain ⟨x0, hx0, ex⟩ := hev x; obtain ⟨y0, hy0, ey⟩ := hev y; obtain ⟨z0, hz0, ez⟩ := hev z
    rw [ex, ey, ez]
    simp only [μ', quotMult_mk, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    rw [h.1 0 0 0 x0 y0 z0 hx0 hy0 hz0, sgn_zero_left, one_smul]
  · induction x using Submodule.Quotient.induction_on with | H x =>
    induction y using Submodule.Quotient.induction_on with | H y =>
    induction z using Submodule.Quotient.induction_on with | H z =>
    obtain ⟨x0, hx0, ex⟩ := hev x; obtain ⟨y0, hy0, ey⟩ := hev y; obtain ⟨z0, hz0, ez⟩ := hev z
    rw [ex, ey, ez]
    simp only [μ', quotMult_mk]
    rw [h.2 0 0 0 x0 y0 z0 hx0 hy0 hz0, sgn_zero_left, one_smul]
  · have := hmulq S.z0 S.z0
    rw [h0, S.lt_z0, one_smul] at this
    have hE : S.E S.z0 ∈ S.I := (Submodule.Quotient.mk_eq_zero _).1 (by rw [← this]; rfl)
    have hz : (S.z0 : V) ∈ S.I := by
      have := hEinv _ hE
      rwa [← Module.End.mul_apply, S.E_inv.2, Module.End.one_apply] at this
    have := S.lt_of_mem_I hz
    rw [S.lt_z0] at this; exact one_ne_zero this
  · obtain ⟨hJ', hIJ⟩ := ideal_comap_quot S.I S.I_ideal hJ
    have hgr : J.comap S.I.mkQ = J.comap S.I.mkQ ⊓ G.part 0 ⊔ J.comap S.I.mkQ ⊓ G.part 1 := by
      refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
      obtain ⟨x0, h0, x1, h1, rfl⟩ := G.exists_decomp x
      have hx1 : x1 ∈ J.comap S.I.mkQ := hIJ (S.odd_mem_I h1)
      have hx0 : x0 ∈ J.comap S.I.mkQ := by simpa using (J.comap S.I.mkQ).sub_mem hx hx1
      exact Submodule.add_mem_sup ⟨hx0, h0⟩ ⟨hx1, h1⟩
    by_cases htop : J.comap S.I.mkQ = ⊤
    · right
      refine eq_top_iff.2 fun v _ => ?_
      induction v using Submodule.Quotient.induction_on with
      | H v => have : v ∈ J.comap S.I.mkQ := htop ▸ Submodule.mem_top; exact this
    · left
      have hle := S.prop_sI_B ⟨hJ', hgr⟩ htop
      refine eq_bot_iff.2 fun v hv => ?_
      induction v using Submodule.Quotient.induction_on with
      | H v =>
        rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
        exact hle hv

end SKeySet

end DNov
