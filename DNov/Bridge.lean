import DNov.PIone
import S2.IdentB

/-!
# Bridge to `S2Lean`: [ks26, Theorem 6] is proved

[`S2Lean`](https://github.com/ivan8kaygorodov/S2Lean) formalizes the polynomial identities of `𝐒₂`
(the paper [ks26]); its theorem `S2Paper.identB : Tid S2 = TAN` says that the identities of `𝐒₂`
are exactly the consequences of (eq:anov) and (eq:rc). Here we identify the two models of the free
nonassociative algebra (`Tr →₀ ℂ` and `S2Paper.FA = ℂ[FreeMagma ℕ]`) and obtain
`ksT_proved`: every identity of `𝐒₂` is a consequence of (eq:anov) and (eq:rc) in our sense.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr

/-- `Tr → FreeMagma ℕ` -/
def toFM : Tr → FreeMagma ℕ
  | leaf k => FreeMagma.of k
  | node u v => toFM u * toFM v

/-- `FreeMagma ℕ → Tr` -/
def ofFM : FreeMagma ℕ → Tr
  | FreeMagma.of k => leaf k
  | FreeMagma.mul x y => node (ofFM x) (ofFM y)

lemma ofFM_toFM : ∀ w : Tr, ofFM (toFM w) = w
  | leaf _ => rfl
  | node u v => by
    show ofFM (FreeMagma.mul (toFM u) (toFM v)) = _
    rw [ofFM, ofFM_toFM u, ofFM_toFM v]

lemma toFM_ofFM : ∀ x : FreeMagma ℕ, toFM (ofFM x) = x
  | FreeMagma.of _ => rfl
  | FreeMagma.mul x y => by rw [ofFM, toFM, toFM_ofFM x, toFM_ofFM y]; rfl

/-- monomials of the two models -/
def eTr : Tr ≃ FreeMagma ℕ := ⟨toFM, ofFM, ofFM_toFM, toFM_ofFM⟩

/-- the identification `ℂ⟨Tr⟩ ≃ S2Paper.FA` -/
noncomputable def psiB : (Tr →₀ ℂ) ≃ₗ[ℂ] S2Paper.FA :=
  (Finsupp.domLCongr eTr).trans
    (MonoidAlgebra.coeffLinearEquiv (R := ℂ) (S := ℂ) (M := FreeMagma ℕ)).symm

lemma psiB_single (w : Tr) (c : ℂ) : psiB (Finsupp.single w c) = c • S2Paper.mon (toFM w) := by
  simp only [psiB, LinearEquiv.trans_apply, Finsupp.domLCongr_single, S2Paper.mon]
  rw [MonoidAlgebra.smul_single', mul_one]
  rfl

lemma psiB_mulP (f g : Tr →₀ ℂ) : psiB (mulP f g) = psiB f * psiB g := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h1 h2 => simp only [map_add, LinearMap.add_apply, h1, h2, add_mul]
  | single u a =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' h1 h2 => simp only [map_add, h1, h2, mul_add]
    | single v b =>
      rw [mulP_single, psiB_single, psiB_single, psiB_single, smul_mul_smul_comm, ← S2Paper.mon_mul]
      rfl

lemma psiB_substT (σ : ℕ → Tr →₀ ℂ) : ∀ w : Tr,
    psiB (substT σ w) = S2Paper.ev (fun i => psiB (σ i)) (S2Paper.mon (toFM w))
  | leaf k => by simp [substT, toFM, S2Paper.mon_of]
  | node u v => by
    rw [substT, psiB_mulP, psiB_substT σ u, psiB_substT σ v, toFM, S2Paper.mon_mul, map_mul]

lemma psiB_subst (σ : ℕ → Tr →₀ ℂ) (f : Tr →₀ ℂ) :
    psiB (subst σ f) = S2Paper.ev (fun i => psiB (σ i)) (psiB f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h1 h2 => simp only [map_add, h1, h2]
  | single w a =>
    rw [show Finsupp.single w a = a • Finsupp.single w 1 by simp, map_smul, map_smul, subst_single,
      psiB_substT, map_smul, psiB_single, one_smul, map_smul]

lemma psiB_anovP : psiB (anovP (K := ℂ)) = -S2Paper.anovP := by
  simp only [anovP, S2Paper.anovP, map_add, map_sub, psiB_single, one_smul, toFM, S2Paper.mon_mul,
    S2Paper.mon_of]
  abel

lemma psiB_rcP : psiB (rcP (K := ℂ)) = S2Paper.rcP := by
  simp only [rcP, S2Paper.rcP, map_sub, psiB_single, one_smul, toFM, S2Paper.mon_mul, S2Paper.mon_of]

/-- the image of the consequences of `S` is a T-ideal of `S2Paper.FA` -/
lemma isTIdeal_map_cons (S : Set (Tr →₀ ℂ)) :
    S2Paper.IsTIdeal (Submodule.map psiB.toLinearMap (consSub S)) := by
  refine ⟨fun f g hf => ?_, fun φ f hf => ?_⟩
  · obtain ⟨f', hf', rfl⟩ := hf
    obtain ⟨g', rfl⟩ := psiB.surjective g
    exact ⟨⟨mulP f' g', Cons.mulR g' hf', psiB_mulP f' g'⟩, ⟨mulP g' f', Cons.mulL g' hf', psiB_mulP g' f'⟩⟩
  · obtain ⟨f', hf', rfl⟩ := hf
    refine ⟨subst (fun i => psiB.symm (φ (S2Paper.X i))) f', Cons.subst _ hf', ?_⟩
    show psiB _ = _
    rw [psiB_subst, S2Paper.hom_eq_ev φ]
    simp

/-- the consequences of (eq:anov), (eq:rc) in the two models agree -/
lemma TAN_le_map : S2Paper.TAN ≤ Submodule.map psiB.toLinearMap (consSub {anovP (K := ℂ), rcP}) := by
  refine S2Paper.Tgen_le _ (isTIdeal_map_cons _) ?_
  rintro f (rfl | rfl)
  · refine ⟨(-1 : ℂ) • anovP, Cons.smul (-1) (Cons.gen (by simp)), ?_⟩
    show psiB _ = _
    rw [map_smul, psiB_anovP]; simp
  · exact ⟨rcP, Cons.gen (by simp), psiB_rcP⟩

/-- the coordinates `cS : S2Paper.S2 ≃ ℂ²` turn `S2Paper.S2` into `𝐍(ℂ,1)` -/
lemma cS_lift (a : ℕ → S2Paper.S2) : ∀ w : Tr,
    S2Paper.cS (FreeMagma.lift a (toFM w)) = eval (NF (K := ℂ) ℂ 1) (fun k => S2Paper.cS (a k)) w
  | leaf k => by simp [toFM, Tr.eval]
  | node u v => by
    rw [toFM, map_mul, S2Paper.cS_mul, cS_lift a u, cS_lift a v, Tr.eval, NF_apply, one_mul]

lemma cS_ev (a : ℕ → S2Paper.S2) (f : Tr →₀ ℂ) :
    S2Paper.cS (S2Paper.ev a (psiB f)) = evalP (NF (K := ℂ) ℂ 1) (fun k => S2Paper.cS (a k)) f := by
  rw [evalP_lc]
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h1 h2 => simp only [map_add, h1, h2]
  | single w c =>
    rw [psiB_single, map_smul, S2Paper.ev_mon, map_smul, cS_lift, Finsupp.linearCombination_single]

/-- identities of `𝐍(ℂ,1)` are identities of `S2Paper.S2` -/
lemma ident_transfer (f : Tr →₀ ℂ) (h : IsIdent (NF (K := ℂ) ℂ 1) f) :
    S2Paper.IsIdentity S2Paper.S2 (psiB f) := by
  intro a
  apply S2Paper.cS.injective
  rw [cS_ev, h, map_zero]

/-- **[ks26, Theorem 6]** (from `S2Lean`): every identity of `𝐒₂` is a consequence of (eq:anov) and
(eq:rc) -/
theorem ksT_proved : ∀ (m : ℕ) (g : Tr →₀ ℂ), IsML m g → IsIdent (S2 (K := ℂ)) g →
    Cons {anovP, rcP} g := by
  intro m g _ hg
  have h2 := ident_transfer g ((ident_iso S2iso g).1 hg)
  have h3 : psiB g ∈ S2Paper.TAN := by rw [← S2Paper.identB]; exact h2
  obtain ⟨g', hg', he⟩ := TAN_le_map h3
  have : g' = g := psiB.injective he
  subst this; exact hg'

/-- **[ks26, Theorem 6]**, semantic form: identities of `𝐒₂` hold in all anti-Novikov algebras -/
theorem ks6_proved : ∀ (n : ℕ) (f : Tr →₀ ℂ), IsML n f → IsIdent (S2 (K := ℂ)) f →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (μ : Mult ℂ V), IsDNov (-1 : ℂ) μ → IsIdent μ f := by
  intro n f hf h V _ _ μ hμ
  refine cons_sound μ (fun s hs => ?_) (ksT_proved n f hf h)
  rcases hs with rfl | rfl
  · exact anovP_ident hμ
  · exact rcP_ident hμ

end DNov
