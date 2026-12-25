import DNov.Bridge

/-!
# §7 over `ℂ` without the hypothesis [ks26, Theorem 6]

With `ksT_proved`, `ks6_proved` (from `S2Lean`) the statements that used [ks26, Theorem 6] become
unconditional over `ℂ`.
-/

set_option linter.unusedSectionVars false

namespace DNov

/-- **`prop:piNF` (B)**, the variety, over `ℂ` (unconditional) -/
theorem prop_piNF_B_variety_C {F : Type*} [CommRing F] [Algebra ℂ F] [Nontrivial F] {d : F}
    (hd : ∀ e : ℕ, d ^ e ≠ 0) {n : ℕ} {f : Tr →₀ ℂ} (hf : IsML n f) :
    IsIdent (NF (K := ℂ) F d) f ↔
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V), IsDNov (-1 : ℂ) μ → IsIdent μ f :=
  prop_piNF_B_variety hd ks6_proved hf

/-- **`prop:piNF` (C)**, consequence form, over `ℂ` (unconditional) -/
theorem prop_piNF_C_cons_C {F : Type*} [CommRing F] [Algebra ℂ F] [Nontrivial F] {d : F} {ν : ℕ}
    (hν1 : 1 ≤ ν) (hν : d ^ ν = 0) (hmin : ∀ e < ν, d ^ e ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    {f : Tr →₀ ℂ} (hf : IsML n f) :
    IsIdent (NF (K := ℂ) F d) f ↔ Cons {anovP, rcP, L2nuP ν} f :=
  prop_piNF_C_cons ksT_proved hν1 hν hmin hn hf

/-- **`prop:ks` (C)** over `ℂ`: the multilinear identities of `𝐒₂` are the consequences of
(eq:anov) and (eq:rc) -/
theorem ks_C_cons_C {n : ℕ} {f : Tr →₀ ℂ} (hf : IsML n f) :
    IsIdent (S2 (K := ℂ)) f ↔ Cons {anovP, rcP} f :=
  ks_C_cons ksT_proved hf

/-- **Theorem `thm:G`** (algebra parts) over `ℂ`; only [dit11] remains a hypothesis -/
theorem thm_G_C {F : Type*} [Field F] [Algebra ℂ F] {d : F} (hd : d ≠ 0) (dit : DIT ℂ)
    {r : ℕ} {Vs : Submodule ℂ (Fin r → ℂ)} (hV : Vs ≠ ⊥) {n : ℕ} {f : Tr →₀ ℂ} (hf : IsML n f)
    (hn : 2 ≤ n) :
    (IsIdent (NF (K := ℂ) F d) f ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V),
      IsDNov (-1 : ℂ) μ → IsIdent μ f) ∧
    (IsIdent (WAlg r Vs) f ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V),
      IsDNov (0 : ℂ) μ → IsIdent μ f) :=
  thm_G hd ks6_proved dit hV hf hn

end DNov
