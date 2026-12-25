import DNov.SemisimpleC

/-!
# §4.1: Lemma `lem:W` (C): `𝐖_r(𝐕) ≅ 𝐖_{r'}(𝐕')` iff `𝐕'` is `𝐕` with permuted coordinates
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K : Type*} [Field K] {r : ℕ} {Vs : Submodule K (Fin r → K)}

/-- the elements `f_i` are exactly the nonzero idempotents `e` with `e𝐖 ⊆ K e` -/
lemma fW_iff (x : (Fin r → K) × Vs) :
    (x ≠ 0 ∧ WAlg r Vs x x = x ∧ ∀ y, ∃ c : K, WAlg r Vs x y = c • x) ↔ ∃ i, x = fW i := by
  constructor
  · rintro ⟨hx0, hidem, hline⟩
    obtain ⟨a, v⟩ := x
    simp only [WAlg_apply, Prod.mk.injEq] at hidem
    have hv : v = 0 := by
      have := hidem.2; exact Subtype.ext (by simpa using this.symm)
    subst hv
    have ha : ∀ j, a j * a j = a j := fun j => by
      have := congrFun hidem.1 j; simpa using this
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc; push Not at hc; exact hx0 (by ext j <;> simp [hc j])
    have hai : a i = 1 := by
      have := ha i
      have : a i * (a i - 1) = 0 := by linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hi)
    obtain ⟨c, hc⟩ := hline (fW i)
    simp only [WAlg_apply, fW_fst, Prod.smul_mk, Prod.mk.injEq] at hc
    -- `(a e_i, 0) = c (a, 0)`
    have hci : c = 1 := by
      have := congrFun hc.1 i
      simp [Pi.single_apply, hai] at this
      linear_combination -this
    refine ⟨i, ?_⟩
    ext j
    · have := congrFun hc.1 j
      by_cases hj : j = i
      · subst hj; simp [hai]
      · simp [Pi.single_apply, hj, hci] at this; simp [Pi.single_apply, hj, this]
    · simp
  · rintro ⟨i, rfl⟩
    refine ⟨fun h => by have := congrArg (fun p => p.1 i) h; simp at this, ?_, fun y => ⟨y.1 i, ?_⟩⟩
    · ext j <;> simp [Pi.single_apply]
    · ext j <;> simp [Pi.single_apply]; split_ifs with h <;> simp [h]

lemma fW_mul_left (x : (Fin r → K) × Vs) (i : Fin r) :
    WAlg r Vs x (fW i) = (x.1 i + (x.2 : Fin r → K) i) • fW i := by
  ext j <;> simp [Pi.single_apply]; split_ifs with h <;> simp [h]

lemma fW_mul_right (x : (Fin r → K) × Vs) (i : Fin r) :
    WAlg r Vs (fW i) x = x.1 i • fW i := by
  ext j <;> simp [Pi.single_apply]; split_ifs with h <;> simp [h]

lemma fW_ne_zero (i : Fin r) : (fW (Vs := Vs) i) ≠ 0 := fun h => by
  have := congrArg (fun p => p.1 i) h; simp at this

/-- isomorphisms map the `f_i` to the `f'_j` -/
lemma iso_fW {r' : ℕ} {Vs' : Submodule K (Fin r' → K)} (Φ : MIso (WAlg r Vs) (WAlg r' Vs')) (i : Fin r) :
    ∃ j, Φ.e (fW i) = fW j := by
  rw [← fW_iff]
  obtain ⟨h0, hid, hline⟩ := (fW_iff (fW (Vs := Vs) i)).2 ⟨i, rfl⟩
  refine ⟨fun h => h0 (Φ.e.injective (by rw [h, map_zero])), by rw [← Φ.map_mul, hid], fun y => ?_⟩
  obtain ⟨c, hc⟩ := hline (Φ.e.symm y)
  refine ⟨c, ?_⟩
  have := congrArg Φ.e hc
  rwa [Φ.map_mul, LinearEquiv.apply_symm_apply, map_smul] at this

/-- **Lemma `lem:W` (C).** -/
theorem lem_W_C {r' : ℕ} (Vs' : Submodule K (Fin r' → K)) :
    Isom (WAlg r Vs) (WAlg r' Vs') ↔
      ∃ σ : Fin r ≃ Fin r', Vs' = Vs.map (LinearEquiv.funCongrLeft K K σ.symm).toLinearMap := by
  constructor
  · rintro ⟨Φ⟩
    classical
    choose π hπ using iso_fW Φ
    let Ψ : MIso (WAlg r' Vs') (WAlg r Vs) := ⟨Φ.e.symm, fun x y => by
      apply Φ.e.injective
      rw [Φ.map_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]⟩
    choose π' hπ' using iso_fW Ψ
    have h1 : ∀ i, π' (π i) = i := fun i => by
      have := hπ' (π i)
      rw [← hπ i] at this
      simp only [Ψ, LinearEquiv.symm_apply_apply] at this
      by_contra hne
      have := congrArg (fun p => p.1 i) this
      simp [Pi.single_apply, Ne.symm hne] at this
    have h2 : ∀ j, π (π' j) = j := fun j => by
      have := hπ (π' j)
      rw [← hπ' j] at this
      simp only [Ψ, LinearEquiv.apply_symm_apply] at this
      by_contra hne
      have := congrArg (fun p => p.1 j) this
      simp [Pi.single_apply, Ne.symm hne] at this
    let σ : Fin r ≃ Fin r' := ⟨π, π', h1, h2⟩
    -- coordinates of `Φ x`
    have hlam : ∀ x i, (Φ.e x).1 (π i) = x.1 i := by
      intro x i
      have := congrArg Φ.e (fW_mul_right x i)
      rw [Φ.map_mul, hπ, fW_mul_right, map_smul, hπ] at this
      exact smul_left_injective K (fW_ne_zero (Vs := Vs') (π i)) this
    have hpsi : ∀ x i, (Φ.e x).1 (π i) + ((Φ.e x).2 : Fin r' → K) (π i) = x.1 i + (x.2 : Fin r → K) i := by
      intro x i
      have := congrArg Φ.e (fW_mul_left x i)
      rw [Φ.map_mul, hπ, fW_mul_left, map_smul, hπ] at this
      exact smul_left_injective K (fW_ne_zero (Vs := Vs') (π i)) this
    have hv : ∀ x i, ((Φ.e x).2 : Fin r' → K) (π i) = (x.2 : Fin r → K) i := by
      intro x i; have := hpsi x i; rw [hlam] at this; linear_combination this
    refine ⟨σ, le_antisymm (fun v' hv' => ?_) ?_⟩
    · refine ⟨((Φ.e.symm (0, ⟨v', hv'⟩)).2 : Fin r → K), (Φ.e.symm (0, ⟨v', hv'⟩)).2.2, ?_⟩
      funext j
      simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      have := hv (Φ.e.symm (0, ⟨v', hv'⟩)) (σ.symm j)
      rw [LinearEquiv.apply_symm_apply] at this
      simp only [σ, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, h2] at this
      exact this.symm
    · rintro _ ⟨v, hv0, rfl⟩
      have hm := (Φ.e ((0 : Fin r → K), ⟨v, hv0⟩)).2.2
      convert hm using 1
      funext j
      simp only [LinearEquiv.coe_coe, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
      have := hv ((0 : Fin r → K), ⟨v, hv0⟩) (σ.symm j)
      simp only [σ, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, h2] at this
      exact this.symm
  · rintro ⟨σ, rfl⟩
    let P := LinearEquiv.funCongrLeft K K σ.symm
    refine ⟨⟨LinearEquiv.prodCongr P (P.submoduleMap Vs), fun x y => ?_⟩⟩
    ext j
    · simp [P, LinearEquiv.funCongrLeft_apply]
    · rfl

end DNov

namespace DNov

variable {K : Type*} [Field K] {r : ℕ} {Vs : Submodule K (Fin r → K)}

/-- `lem:W` (A), semisimplicity: `𝐖_r(𝐕)` (trivially graded) is semisimple -/
theorem lem_W_semisimple : IsSemisimpleS (Grading.trivial (WAlg r Vs)) := by
  have h := (isDNovSuper_trivial_iff (0 : K) _).2 (lem_W_bicom (Vs := Vs))
  exact (lem_ss_B h).2.2.2 fun I hI h0 => lem_W_noZeroSq I hI.1 h0

/-- a simple algebra is a simple superalgebra for the trivial grading -/
lemma simpleSuper_trivial {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V} (h : IsSimple μ) :
    IsSimpleSuper (Grading.trivial μ) := ⟨h.1, fun I hI => h.2 I hI.1⟩

/-- a simple `δ`-Novikov algebra is semisimple -/
lemma semi_of_simple {V : Type*} [AddCommGroup V] [Module K V] {μ : Mult K V} (hs : IsSimple μ) :
    IsSemisimpleS (Grading.trivial μ) := by
  intro I hI hsol
  rcases hs.2 I hI.1 with h0 | ht
  · exact h0
  · exfalso
    obtain ⟨n, hn⟩ := hsol
    have hall : ∀ m, dser μ I m = ⊤ := by
      intro m
      induction m with
      | zero => exact ht
      | succ m ih =>
        rw [dser, ih]
        rcases hs.2 (prodSp μ ⊤ ⊤) (fun x y _ => ⟨mul_mem_prodSp trivial trivial,
          mul_mem_prodSp trivial trivial⟩) with h0 | h0
        · exfalso; apply hs.1; ext x y
          have : μ x y ∈ prodSp μ ⊤ ⊤ := mul_mem_prodSp trivial trivial
          rw [h0, Submodule.mem_bot] at this; simp [this]
        · exact h0
    apply hs.1; ext x y
    have : x ∈ dser μ I n := (hall n).symm ▸ Submodule.mem_top
    rw [hn, Submodule.mem_bot] at this; simp [this]

/-- **Theorem D**, converse: `ℂ`, `𝐒₂` and all `𝐖_r(𝐕)` are semisimple; direct sums of simple
superalgebras are semisimple by `lem_ss_C` -/
theorem thm_D_converse [CharZero K] [IsAlgClosed K] :
    IsSemisimpleS (Grading.trivial (mulK K)) ∧ IsSemisimpleS (Grading.trivial (S2 (K := K))) ∧
    IsSemisimpleS (Grading.trivial (WAlg r Vs)) := by
  obtain ⟨-, hCs, -, hSs⟩ := thm_A_converse (K := K) (-1)
  exact ⟨semi_of_simple hCs, semi_of_simple hSs, lem_W_semisimple⟩

end DNov
