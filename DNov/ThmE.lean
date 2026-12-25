import DNov.ThmEm1b
import DNov.ThmE0
import DNov.ThmE2

/-!
# §5: **Theorem `thm:E`** (simple `δ`-Novikov superalgebras of arbitrary dimension, `δ ≠ 1`)
-/

set_option linter.unusedSectionVars false

universe u v

namespace DNov

variable {K : Type u} {V : Type v} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {μ : Mult K V} {G : Grading μ} {δ : K}

/-- with `𝔄₁ = 0` the superalgebra is an ordinary `δ`-Novikov algebra, and simple -/
lemma even_of_odd_bot (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G) (h1 : G.part 1 = ⊥) :
    IsDNov δ μ ∧ IsSimple μ := by
  have hev : ∀ v, v ∈ G.part 0 := by
    intro v
    obtain ⟨v0, h0, v1, hv1, rfl⟩ := G.exists_decomp v
    rw [h1, Submodule.mem_bot] at hv1; rw [hv1, add_zero]; exact h0
  refine ⟨⟨fun x y z => ?_, fun x y z => ?_⟩, hs.1, fun I hI => hs.2 I ⟨hI, ?_⟩⟩
  · simpa [sgn_zero_left] using hS.1 0 0 0 x y z (hev x) (hev y) (hev z)
  · simpa [sgn_zero_left] using hS.2 0 0 0 x y z (hev x) (hev y) (hev z)
  · refine le_antisymm (fun v hv => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hv, hev v⟩)) (sup_le inf_le_left inf_le_left)

/-- **Theorem `thm:E`.** Let `δ ≠ 1` and let `𝔄` be a simple `δ`-Novikov superalgebra of arbitrary
dimension. Then `𝔄₁ = 0`, and `𝔄` is commutative and associative, or `δ = −1` and `𝔄 ≅ 𝐍(𝓕, d)`
for a field `𝓕 ⊇ K` (the centroid of `𝔄`) and `0 ≠ d ∈ 𝓕`. -/
theorem thm_E (hS : IsDNovSuper δ G) (hs : IsSimpleSuper G) (hδ : δ ≠ 1) :
    G.part 1 = ⊥ ∧ (((∀ x y, μ x y = μ y x) ∧ (∀ x y z, μ (μ x y) z = μ x (μ y z))) ∨
      (δ = -1 ∧ ∃ (F : Type v) (_ : Field F) (_ : Algebra K F) (d : F), d ≠ 0 ∧
        Isom μ (NF (K := K) F d))) := by
  by_cases h0 : δ = 0
  · subst h0; obtain ⟨a, b, c⟩ := thm_E_zero hS hs; exact ⟨a, Or.inl ⟨b, c⟩⟩
  by_cases hm : δ = -1
  · subst hm
    have h1 := anov_odd_bot hS hs
    obtain ⟨hD, hsim⟩ := even_of_odd_bot hS hs h1
    refine ⟨h1, ?_⟩
    rcases anov_simple hD hsim with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfl, h⟩
  · obtain ⟨a, b, c⟩ := thm_E_generic hS hs ⟨h0, hδ, hm⟩; exact ⟨a, Or.inl ⟨b, c⟩⟩

/-- **Theorem `thm:E`, converse**: simple commutative associative algebras are simple `δ`-Novikov
algebras for every `δ`, and the algebras `𝐍(𝓕, d)` (`𝓕` a field, `d ≠ 0`) are simple
non-commutative anti-Novikov algebras. -/
theorem thm_E_converse (δ : K) :
    (∀ (W : Type v) [AddCommGroup W] [Module K W] (ν : Mult K W), IsSimple ν →
      (∀ x y, ν x y = ν y x) → (∀ x y z, ν (ν x y) z = ν x (ν y z)) → IsDNov δ ν) ∧
    (∀ (F : Type v) [Field F] [Algebra K F] (d : F), d ≠ 0 →
      IsDNov (-1 : K) (NF (K := K) F d) ∧ IsSimple (NF (K := K) F d) ∧
        ∃ x y, NF (K := K) F d x y ≠ NF (K := K) F d y x) :=
  ⟨fun _ _ _ _ _ hc ha => rem_apl_A δ hc ha,
    fun _ _ _ _ hd => ⟨lem_NF_A _, (lem_NF_B hd).1, (lem_NF_B hd).2⟩⟩

end DNov
