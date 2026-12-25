import DNov.Dit
import DNov.BridgeOne

/-!
# Consequences of `dit_proved`: `prop:piW` and `thm:G` without hypotheses

Over `ℂ` (the setting of the paper) `prop:piW` (A), `thm:G` and its superalgebra part hold with no
cited hypotheses.
-/

set_option linter.unusedSectionVars false

namespace DNov

universe u

/-- **`prop:piW` (A)**, the variety (unconditional): `𝐖_r(𝐕)` (`𝐕 ≠ 0`) generates the variety of
bicommutative algebras -/
theorem prop_piW_variety' {K : Type u} [Field K] {r : ℕ} {Vs : Submodule K (Fin r → K)} (hV : Vs ≠ ⊥)
    {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) (hn : 2 ≤ n) :
    IsIdent (WAlg r Vs) f ↔ ∀ (V : Type u) [AddCommGroup V] [Module K V] (μ : Mult K V),
      IsDNov (0 : K) μ → IsIdent μ f :=
  prop_piW_variety (dit_proved K) hV hf hn

/-- **Theorem `thm:G`** (algebra parts) over `ℂ`, with no hypotheses -/
theorem thm_G_full {F : Type*} [Field F] [Algebra ℂ F] {d : F} (hd : d ≠ 0)
    {r : ℕ} {Vs : Submodule ℂ (Fin r → ℂ)} (hV : Vs ≠ ⊥) {n : ℕ} {f : Tr →₀ ℂ} (hf : IsML n f)
    (hn : 2 ≤ n) :
    (IsIdent (NF (K := ℂ) F d) f ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V),
      IsDNov (-1 : ℂ) μ → IsIdent μ f) ∧
    (IsIdent (WAlg r Vs) f ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V),
      IsDNov (0 : ℂ) μ → IsIdent μ f) :=
  thm_G_C hd (dit_proved ℂ) hV hf hn

/-- **Theorem `thm:G` (B)**, superalgebra part, with no hypotheses: `𝐖_r(𝐕) ⊗ G` (`𝐕 ≠ 0`)
generates the variety of bicommutative superalgebras -/
theorem thm_G_super_B' {r : ℕ} {Vs : Submodule ℂ (Fin r → ℂ)} (hV : Vs ≠ ⊥)
    (par : ℕ → Bool) {n : ℕ} (hn : 2 ≤ n) {f : S2Paper.FA}
    (hf : S2Paper.IsMLOn (Multiset.range n) f) :
    S2Paper.IsGrId (S2Paper.tensG (S2Paper.BilAlg (WAlg r Vs))) par f ↔
    ∀ (A : Type) [NonUnitalNonAssocRing A] [Module ℂ A] [IsScalarTower ℂ A A]
      [SMulCommClass ℂ A A] (Γ : S2Paper.Z2Grad A), S2Paper.IsVSuper bicomS Γ →
      S2Paper.IsGrId Γ par f :=
  thm_G_super_B (dit_proved ℂ) hV par hn hf

end DNov
