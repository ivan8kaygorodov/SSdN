import DNov.SKeyLemma

/-!
# §2.3: Theorem A (`thm:A`)

Every simple finite-dimensional `δ`-Novikov superalgebra over an algebraically closed field of
characteristic zero has `𝔄₁ = 0` and is `≅ ℂ`, or `δ = −1` and `≅ 𝐒₂`.

The case `δ = 1` uses the theorem of Liu, Pei and Xia [lpx19] (simple finite-dimensional Novikov
superalgebras have zero odd part); it is an explicit hypothesis `hlpx`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [IsAlgClosed K] [FiniteDimensional K V]
  [CharZero K] {δ : K} {μ : Mult K V} {G : Grading μ}

lemma part0_top_of_odd_bot (hodd : G.part 1 = ⊥) : G.part 0 = ⊤ := by
  have := G.compl.sup_eq_top; rwa [hodd, sup_bot_eq] at this

lemma isDNov_of_odd_bot (h : IsDNovSuper δ G) (hodd : G.part 1 = ⊥) : IsDNov δ μ := by
  have h0 := part0_top_of_odd_bot hodd
  have hm : ∀ x, x ∈ G.part 0 := fun x => h0 ▸ Submodule.mem_top
  refine ⟨fun x y z => ?_, fun x y z => ?_⟩
  · simpa [sgn_zero_left] using h.1 0 0 0 x y z (hm x) (hm y) (hm z)
  · simpa [sgn_zero_left] using h.2 0 0 0 x y z (hm x) (hm y) (hm z)

lemma isSimple_of_odd_bot (hS : IsSimpleSuper G) (hodd : G.part 1 = ⊥) : IsSimple μ := by
  have h0 := part0_top_of_odd_bot hodd
  refine ⟨hS.1, fun I hI => hS.2 I ⟨hI, ?_⟩⟩
  rw [h0, hodd, inf_top_eq, inf_bot_eq, sup_bot_eq]

/-- in a simple superalgebra, `𝔄² = 𝔄`, so it is not right nilpotent -/
lemma not_rightNil_of_simpleSuper (hS : IsSimpleSuper G) : ¬ IsRightNil μ := by
  have hgr : IsGradedIdeal G (rpow μ 1) := by
    refine ⟨fun x y hy => ⟨Submodule.subset_span ⟨x, trivial, y, rfl⟩,
      Submodule.subset_span ⟨y, trivial, x, rfl⟩⟩, ?_⟩
    refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, -, x, rfl⟩
    obtain ⟨u0, hu0, u1, hu1, rfl⟩ := G.exists_decomp u
    obtain ⟨x0, hx0, x1, hx1, rfl⟩ := G.exists_decomp x
    have hm : ∀ a b, μ a b ∈ rpow μ 1 := fun a b => Submodule.subset_span ⟨a, trivial, b, rfl⟩
    simp only [map_add, LinearMap.add_apply]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_left ⟨hm _ _, by simpa using G.mul_mem 0 0 _ _ hu0 hx0⟩
    · exact Submodule.mem_sup_right ⟨hm _ _, by simpa using G.mul_mem 1 0 _ _ hu1 hx0⟩
    · exact Submodule.mem_sup_right ⟨hm _ _, by simpa using G.mul_mem 0 1 _ _ hu0 hx1⟩
    · exact Submodule.mem_sup_left ⟨hm _ _, by
        have := G.mul_mem 1 1 _ _ hu1 hx1; rwa [show (1 + 1 : ZMod 2) = 0 from rfl] at this⟩
  have h1 : rpow μ 1 = ⊤ := by
    rcases hS.2 _ hgr with h0 | h0
    · exfalso; apply hS.1; ext x y
      have : μ x y ∈ rpow μ 1 := Submodule.subset_span ⟨x, trivial, y, rfl⟩
      rw [h0, Submodule.mem_bot] at this; simpa using this
    · exact h0
  have hall : ∀ n, rpow μ n = ⊤ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [rpow, ih]; exact h1
  rintro ⟨k, hk⟩
  apply hS.1; ext x y
  have : x ∈ rpow μ k := (hall k).symm ▸ Submodule.mem_top
  rw [hk, Submodule.mem_bot] at this; simp [this]

section ideals

variable (h : IsDNovSuper δ G)

lemma piS_sup_zero (S : Set (Module.Dual K (G.part 0))) {κ : Module.Dual K (G.part 0)} (hκ : κ ∉ S)
    {v : V} (hv : v ∈ ⨆ ν ∈ S, prsD μ (G.part 0) ν) : piS h κ v = 0 := by
  induction hv using Submodule.iSup_induction' with
  | mem ν x hx =>
    by_cases hν : ν ∈ S
    · rw [iSup_pos hν] at hx; exact piS_ne h (fun e => hκ (by rw [e]; exact hν)) hx
    · rw [iSup_neg hν, Submodule.mem_bot] at hx; simp [hx]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]

include h in
/-- the "in particular" part of `lem:sroot`: sums of root subspaces closed under `κ₀ = δκ` are
graded ideals -/
theorem lem_sroot_ideal (S : Set (Module.Dual K (G.part 0)))
    (hS : ∀ κ0 ∈ S, κ0 ∈ sroots h → ∀ κ, κ ∉ S → κ ∈ sroots h → κ0 ≠ δ • κ) :
    IsGradedIdeal G (⨆ ν ∈ S, prsD μ (G.part 0) ν) := by
  set J := ⨆ ν ∈ S, prsD μ (G.part 0) ν
  have hsub : ∀ ν ∈ S, prsD μ (G.part 0) ν ≤ J := fun ν hν => le_biSup (prsD μ (G.part 0)) hν
  have hgen : ∀ ν0 ∈ S, ∀ x ∈ prsD μ (G.part 0) ν0, ∀ y, μ y x ∈ J ∧ μ x y ∈ J := by
    intro ν0 hν0 x hx y
    have hν0r : ν0 ∈ sroots h ∨ x = 0 := by
      by_cases hr : ν0 ∈ sroots h
      · exact Or.inl hr
      · exact Or.inr (mem_prsD_eq_zero h hr hx)
    rcases hν0r with hν0r | rfl
    swap
    · simp only [map_zero, LinearMap.zero_apply]; exact ⟨J.zero_mem, J.zero_mem⟩
    refine ⟨mem_iSup_of_piS h S fun κ hκ => ?_,
      hsub ν0 hν0 (prs_invariant (pcomm_even h) ν0 y hx)⟩
    by_cases hκr : κ ∈ sroots h
    · exact lem_sroot h (fun e => hκ (by rw [e]; exact hν0)) (hS ν0 hν0 hν0r κ hκ hκr) y hx
    · exact piS_eq_zero_of_not_root h hκr _
  refine ⟨fun y x hx => ?_, ?_⟩
  · induction hx using Submodule.iSup_induction' with
    | mem ν x hx =>
      by_cases hν : ν ∈ S
      · rw [iSup_pos hν] at hx; exact hgen ν hν x hx y
      · rw [iSup_neg hν, Submodule.mem_bot] at hx; subst hx; simp
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [map_add, LinearMap.add_apply]
      exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  · refine le_antisymm (fun v hv => ?_) (sup_le inf_le_left inf_le_left)
    obtain ⟨v0, h0, v1, h1, rfl⟩ := G.exists_decomp v
    have hz : ∀ κ, κ ∉ S → piS h κ v0 = 0 ∧ piS h κ v1 = 0 := fun κ hκ => by
      have := piS_sup_zero h S hκ hv
      rw [map_add] at this
      exact G.eq_zero_of_add (piS_part h κ h0) (piS_part h κ h1) this
    exact Submodule.add_mem_sup ⟨mem_iSup_of_piS h S fun κ hκ => (hz κ hκ).1, h0⟩
      ⟨mem_iSup_of_piS h S fun κ hκ => (hz κ hκ).2, h1⟩

end ideals

/-- **Theorem A.** -/
theorem thm_A (h : IsDNovSuper δ G) (hS : IsSimpleSuper G)
    (hlpx : δ = 1 → G.part 1 = ⊥) :
    G.part 1 = ⊥ ∧ (Isom μ (mulK K) ∨ (δ = -1 ∧ Isom μ (S2 (K := K)))) := by
  classical
  have hP := pcomm_even h
  -- a nonzero root
  obtain ⟨l, hl, hl0⟩ : ∃ l : Module.Dual K (G.part 0), prsD μ (G.part 0) l ≠ ⊥ ∧ l ≠ 0 := by
    by_contra hc; push Not at hc
    exact not_rightNil_of_simpleSuper hS ((lem_snil_rnil h).2 fun l hl => hc l hl)
  obtain ⟨z0', hz0'⟩ : ∃ z : G.part 0, l z ≠ 0 := by
    by_contra hc; push Not at hc; exact hl0 (LinearMap.ext hc)
  set z0 := (l z0')⁻¹ • z0'
  have hz0 : l z0 = 1 := by simp [z0, hz0']
  by_cases hδ1 : δ = 1
  · have hodd := hlpx hδ1
    refine ⟨hodd, Or.inl ?_⟩
    subst hδ1
    exact lem_nov_simple (isDNov_of_odd_bot h hodd) (isSimple_of_odd_bot hS hodd)
  -- the graded ideal `∑ 𝔄_{δ^{-k} λ}` (for `δ = 0`: `𝔄_λ`)
  let S : Set (Module.Dual K (G.part 0)) := if δ = 0 then {l} else Set.range fun k : ℕ => (δ⁻¹) ^ k • l
  have hSid : IsGradedIdeal G (⨆ ν ∈ S, prsD μ (G.part 0) ν) := by
    refine lem_sroot_ideal h S fun κ0 hκ0 _ κ hκ _ => ?_
    by_cases hδ0 : δ = 0
    · simp only [S, hδ0, if_true, Set.mem_singleton_iff] at hκ0 ⊢
      subst hκ0; simpa [hδ0] using hl0
    · simp only [S, hδ0, if_false, Set.mem_range] at hκ0 hκ
      obtain ⟨j, rfl⟩ := hκ0
      intro e
      apply hκ
      refine ⟨j + 1, ?_⟩
      have : κ = δ⁻¹ • (δ⁻¹) ^ j • l := by rw [e, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
      rw [this, smul_smul, pow_succ']
  have hlS : l ∈ S := by
    by_cases hδ0 : δ = 0
    · simp [S, hδ0]
    · simp only [S, hδ0, if_false]; exact ⟨0, by simp⟩
  have htop : (⨆ ν ∈ S, prsD μ (G.part 0) ν) = ⊤ := by
    rcases hS.2 _ hSid with h0 | h0
    · exfalso; apply hl; rw [eq_bot_iff, ← h0]; exact le_biSup (prsD μ (G.part 0)) hlS
    · exact h0
  -- every root lies in `S`
  have hroots : ∀ κ ∈ sroots h, κ ∈ S := by
    intro κ hκ
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((mem_sroots h).1 hκ)
    apply hx0
    have := piS_sup_zero h S hn (htop ▸ Submodule.mem_top : x ∈ ⨆ ν ∈ S, prsD μ (G.part 0) ν)
    rwa [piS_of_mem h hx, if_pos rfl] at this
  have hlt : lext G l (z0 : V) = 1 := by rw [lext_even, hz0]
  have hlt0 : lext G l ≠ 0 := fun e => by rw [e] at hlt; simp at hlt
  by_cases hδ0 : δ = 0
  · -- the case `δ = 0`
    have hV : ∀ x, x ∈ prsD μ (G.part 0) l := by
      intro x
      have hx : x ∈ ⨆ ν ∈ S, prsD μ (G.part 0) ν := htop ▸ Submodule.mem_top
      simpa [S, hδ0] using hx
    obtain ⟨w, -, hw0, ⟨iw, hiw⟩, hwe⟩ := lem_snil_eigvec h l hl
    have hyw : ∀ y, μ y w ∈ K ∙ w := by
      refine G.induction (fun j y hy => ?_) (fun a b ha hb => by
        rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
      have := h.1 iw j 0 w y z0 hiw hy z0.2
      rw [hδ0, zero_smul, zero_smul, zero_sub, zero_sub, hwe (μ y z0), hwe z0, hlt, one_smul,
        smul_neg] at this
      have e : μ y w = (sgn (K := K) iw j * lext G l (μ y z0)) • w := by
        have h2 := congrArg (fun t => sgn (K := K) iw j • t) this
        simp only [smul_neg, smul_smul, sgn_sq, one_smul, neg_inj] at h2
        rw [← h2, mul_comm]
      rw [e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
    have hKw : (K ∙ w) = ⊤ := by
      have hid : IsGradedIdeal G (K ∙ w) := by
        refine ⟨fun y x hx => ?_, ?_⟩
        · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
          refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ _ (hyw y), ?_⟩
          rw [map_smul, LinearMap.smul_apply, hwe]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
        · have hle : (K ∙ w) ≤ G.part iw := (Submodule.span_singleton_le_iff_mem _ _).2 hiw
          rcases Grading.part_cases iw with rfl | rfl
          · rw [inf_eq_left.2 hle]; refine le_antisymm le_sup_left (sup_le le_rfl inf_le_left)
          · rw [inf_eq_left.2 hle]; refine le_antisymm le_sup_right (sup_le inf_le_left le_rfl)
      rcases hS.2 _ hid with h0 | h0
      · exact absurd (Submodule.span_singleton_eq_bot.1 h0) hw0
      · exact h0
    have hmulw : ∀ x y, μ x y = lext G l y • x := by
      intro x y
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hKw ▸ Submodule.mem_top : x ∈ K ∙ w)
      rw [map_smul, LinearMap.smul_apply, hwe, smul_comm]
    have hww : lext G l w ≠ 0 := by
      intro e; apply hS.1; ext x y
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hKw ▸ Submodule.mem_top : y ∈ K ∙ w)
      simp [hmulw, e]
    have hiw0 : iw = 0 := by
      rcases Grading.part_cases iw with h' | h'
      · exact h'
      · subst h'; exact absurd (lext_odd l hiw) hww
    subst hiw0
    have hodd : G.part 1 = ⊥ := by
      rw [eq_bot_iff]; intro x hx
      have h0 : x ∈ G.part 0 := by
        have hle : (K ∙ w) ≤ G.part 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hiw
        exact hle (hKw ▸ Submodule.mem_top)
      exact G.mem_both h0 hx
    refine ⟨hodd, diag_model (lext G l) 1 (isDNov_of_odd_bot h hodd) (isSimple_of_odd_bot hS hodd)
      hlt0 (fun x y => by rw [hmulw]; rfl) ?_ ?_⟩
    · rw [eq_top_iff]; intro x _
      exact Submodule.mem_iSup_of_mem 1 (Module.End.mem_eigenspace_iff.2 (by simp))
    · intro c hc hc0; subst hc0
      apply hc; rw [eq_bot_iff]; intro x hx
      have := Module.End.mem_eigenspace_iff.1 hx
      simpa using this
  · -- the case `δ ∉ {0, 1}`
    let SK : SKeySet h := ⟨l, z0, hδ0, hδ1, hl, hz0, fun κ hκ => by
      have := hroots κ hκ
      simpa [S, hδ0, eq_comm] using this⟩
    have hI : SK.I = ⊥ := by
      rcases hS.2 _ SK.prop_sI_A.1 with h0 | h0
      · exact h0
      · exfalso
        have : (z0 : V) ∈ SK.I := h0 ▸ Submodule.mem_top
        have := SK.lt_of_mem_I this
        rw [show SK.lt (z0 : V) = 1 from SK.lt_z0] at this
        exact one_ne_zero this
    have hodd : G.part 1 = ⊥ := by
      rw [eq_bot_iff, ← hI]; exact fun x hx => SK.odd_mem_I hx
    have hN : ∀ y x, SK.N y x = 0 := fun y x => by
      have := SK.N_mem_I y x; rwa [hI, Submodule.mem_bot] at this
    have hmul : ∀ x y, μ x y = SK.lt y • SK.E x := fun x y => by
      rw [SK.lem_form_A x y, hN, add_zero]
    refine ⟨hodd, diag_model SK.lt SK.E (isDNov_of_odd_bot h hodd) (isSimple_of_odd_bot hS hodd)
      (fun e => by have := SK.lt_z0; rw [e] at this; simp at this) hmul ?_ ?_⟩
    · rw [eq_top_iff, ← (prs_decomp hP).1]
      refine iSup_le fun κ => ?_
      intro x hx
      exact Submodule.mem_iSup_of_mem (κ SK.z0) (Module.End.mem_eigenspace_iff.2 (SK.E_apply_of_mem hx))
    · intro c hc hc0; subst hc0
      obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
      have hEx : SK.E x = 0 := by simpa using Module.End.mem_eigenspace_iff.1 hx
      have := congrArg SK.Einv hEx
      rw [← Module.End.mul_apply, SK.E_inv.2, Module.End.one_apply, map_zero] at this
      exact h0 this


/-- Theorem A for algebras: every simple finite-dimensional `δ`-Novikov algebra is `≅ ℂ`, or
`δ = −1` and it is `≅ 𝐒₂` (no citation needed: the odd part is zero) -/
theorem thm_A_alg (h : IsDNov δ μ) (hS : IsSimple μ) :
    Isom μ (mulK K) ∨ (δ = -1 ∧ Isom μ (S2 (K := K))) := by
  have hG := (isDNovSuper_trivial_iff δ μ).2 h
  have hodd : (Grading.trivial μ).part 1 = ⊥ := by simp [Grading.trivial]
  refine (thm_A hG ⟨hS.1, fun I hI => hS.2 I hI.1⟩ fun _ => hodd).2

/-- Theorem A, converse: `ℂ` is a simple `δ`-Novikov algebra for every `δ`, and `𝐒₂` is a simple
anti-Novikov algebra -/
theorem thm_A_converse (δ : K) :
    IsDNov δ (mulK K) ∧ IsSimple (mulK K) ∧ IsDNov (-1 : K) (S2 (K := K)) ∧ IsSimple (S2 (K := K)) := by
  refine ⟨rem_apl_A δ (fun x y => mul_comm x y) (fun x y z => mul_assoc x y z), ⟨?_, ?_⟩,
    (prop_S2_C (-1)).2 rfl, ?_⟩
  · intro h0; have := congrArg (fun f => f 1 1) h0; simp at this
  · intro I hI
    by_cases h0 : I = ⊥
    · exact Or.inl h0
    · right
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      refine eq_top_iff.2 fun y _ => ?_
      have := (hI (y * x⁻¹) x hx).1
      simpa [hx0] using this
  · refine ⟨fun h0 => by have := congrArg (fun f => f (1, 0) (1, 0)) h0; simp at this, fun I hI => ?_⟩
    by_cases h0 : I = ⊥
    · exact Or.inl h0
    right
    obtain ⟨⟨a, b⟩, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hep : ((1 : K), (0 : K)) ∈ I := by
      by_cases ha : a = 0
      · subst ha
        have hb : b ≠ 0 := fun hb => hx0 (by simp [hb])
        have := (hI (1, 0) (0, b) hx).1
        simp only [S2_apply] at this
        simpa [hb] using I.smul_mem b⁻¹ this
      · have h1 := (hI (1, 0) (a, b) hx).2
        simp only [S2_apply] at h1
        have h2 := I.add_mem hx h1
        have : ((2 * a)⁻¹ : K) • ((a, b) + (a * (1 + 0), -(b * (1 + 0)))) = ((1 : K), (0 : K)) := by
          ext <;> simp <;> field_simp <;> ring
        rw [← this]; exact I.smul_mem _ h2
    have hem : ((0 : K), (1 : K)) ∈ I := by
      have := (hI (0, 1) (1, 0) hep).1
      simp only [S2_apply] at this
      simpa using I.neg_mem this
    refine eq_top_iff.2 fun ⟨u, v⟩ _ => ?_
    have := I.add_mem (I.smul_mem u hep) (I.smul_mem v hem)
    simpa using this

end DNov
