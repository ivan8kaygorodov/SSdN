import DNov.Bicom

/-!
# Graded subalgebras as superalgebras

For a graded subspace `𝔅 ⊆ 𝔄` closed under the product, `subGrading` is the induced grading of
`(𝔅, μ|_𝔅)`, and `IsDNovSuper` passes to `𝔅`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {μ : Mult K V} {G : Grading μ}

/-- the induced grading of a graded subalgebra -/
def subGrading (G : Grading μ) (B : Submodule K V) (hcl : ∀ x ∈ B, ∀ y ∈ B, μ x y ∈ B)
    (hgr : B = B ⊓ G.part 0 ⊔ B ⊓ G.part 1) : Grading (subMult μ B hcl) where
  part i := (G.part i).comap B.subtype
  compl := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rw [Submodule.mem_inf] at hx
      have h1 : (x : V) ∈ G.part (0 + 1) := by rw [zero_add]; exact hx.2
      exact (Submodule.mem_bot _).2 (Subtype.ext (G.mem_both hx.1 h1))
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx : (x : V) ∈ B ⊓ G.part 0 ⊔ B ⊓ G.part 1 := hgr ▸ x.2
      obtain ⟨a, ⟨haB, ha⟩, b, ⟨hbB, hb⟩, hab⟩ := Submodule.mem_sup.1 hx
      have e : x = ⟨a, haB⟩ + ⟨b, hbB⟩ := Subtype.ext (by simp [hab])
      rw [e]
      exact Submodule.add_mem_sup (show (⟨a, haB⟩ : B) ∈ (G.part 0).comap B.subtype from ha)
        (show (⟨b, hbB⟩ : B) ∈ (G.part 1).comap B.subtype from hb)
  mul_mem i j x y hx hy := by
    show ((subMult μ B hcl x y : B) : V) ∈ G.part (i + j)
    rw [subMult_coe]; exact G.mul_mem i j _ _ hx hy

lemma isDNovSuper_sub {δ : K} (h : IsDNovSuper δ G) (B : Submodule K V)
    (hcl : ∀ x ∈ B, ∀ y ∈ B, μ x y ∈ B) (hgr : B = B ⊓ G.part 0 ⊔ B ⊓ G.part 1) :
    IsDNovSuper δ (subGrading G B hcl hgr) := by
  refine ⟨fun i j k x y z hx hy hz => Subtype.ext ?_, fun i j k x y z hx hy hz => Subtype.ext ?_⟩
  · simp only [Submodule.coe_sub, Submodule.coe_smul, subMult_coe]
    exact h.1 i j k x y z hx hy hz
  · simp only [Submodule.coe_smul, subMult_coe]
    exact h.2 i j k x y z hx hy hz

end DNov
