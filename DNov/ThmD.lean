import DNov.WAlg

/-!
# §4.2: Theorem D (parts)
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {μ : Mult K V}

lemma rpowI_eq_map {J : Submodule K V} (hcl : ∀ x ∈ J, ∀ y ∈ J, μ x y ∈ J) (n : ℕ) :
    rpowI μ J n = (rpow (subMult μ J hcl) n).map J.subtype := by
  induction n with
  | zero => simp [rpowI, rpow]
  | succ n ih =>
    rw [rpowI, rpow, Submodule.map_span, ih]
    refine le_antisymm (prodSp_le fun a ha b hb => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨a', ha', rfl⟩ := ha
      exact Submodule.subset_span ⟨subMult μ J hcl a' ⟨b, hb⟩, ⟨a', ha', ⟨b, hb⟩, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, hu, x, rfl⟩, rfl⟩
      exact mul_mem_prodSp ⟨u, hu, rfl⟩ x.2

lemma rightNilI_of_rightNil {J : Submodule K V} (hcl : ∀ x ∈ J, ∀ y ∈ J, μ x y ∈ J)
    (h : IsRightNil (subMult μ J hcl)) : IsRightNilI μ J := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [rpowI_eq_map hcl, hn, Submodule.map_bot]⟩

variable [IsAlgClosed K] [FiniteDimensional K V] [CharZero K] {G : Grading μ} {δ : K}

/-- in a semisimple superalgebra `Rad(𝔄) = 0` -/
theorem Rad_eq_bot_of_ss (h : IsDNovSuper δ G) (hss : IsSemisimpleS G) : Rad h = ⊥ :=
  ((lem_ss_B h).1.1 hss) _ (Rad_ideal h)
    (rightNilI_of_rightNil _ (Rad_largest h).2.1)

/-- **Theorem D**, odd part (`δ ∉ {0,1}`): a semisimple superalgebra has `𝔄₁ = 0`, `𝔄₀`-root
subspace zero and all `𝓘_λ = 0`, so `𝔄 = ⊕_λ 𝔅_λ` with every `𝔅_λ ≅ ℂ` or `𝐒₂` (`thm_B_class`) -/
theorem thm_D_odd (h : IsDNovSuper δ G) (hss : IsSemisimpleS G) (hδ0 : δ ≠ 0) (hδ1 : δ ≠ 1) :
    G.part 1 = ⊥ ∧ prsD μ (G.part 0) 0 = ⊥ := by
  have hR := Rad_eq_bot_of_ss h hss
  exact ⟨eq_bot_iff.2 (hR ▸ thm_B_odd h hδ0 hδ1),
    eq_bot_iff.2 (hR ▸ le_Rad h (A0_rootNull h hδ0))⟩

end DNov
