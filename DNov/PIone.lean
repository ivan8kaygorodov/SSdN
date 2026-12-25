import DNov.PnFin

/-!
# §7: Corollary `cor:pionevar`

The paper applies [ks26, Proposition 21]: for a one-variable `f` of degree `n`, its full
linearization `f̃` is symmetric, `C_T(f̃) = δ_{|T|}`, and the polynomial attached to `f` is
`n!·b(a+b)p(a,b) = ∑_t C(n,t) δ_t a^t b^{n−t}`. We formalize the corollary for `f̃` and the
polynomial `P = ∑_t C(n,t) δ_t a^t b^{n−t}` (the passage from `f` to `f̃` is that cited result).
If `b^{2ν} ∣ P`, then `𝔑_ν` lies in the variety `𝔚` defined by `f̃`; hence `𝔚` does not satisfy
`[x,y]^s = 0` for `s < 2ν`, and `c_N(𝔚) ≥ ∑_{i=1}^{2ν−1} C(N,i)` for `N ≥ 2ν`.
-/

set_option linter.unusedSectionVars false

namespace DNov

open Tr Classical Module Polynomial

universe u

variable {K : Type u} [Field K]

/-- the commutator `[x₀, x₁]` -/
noncomputable def comP : Tr →₀ K :=
  Finsupp.single (node (leaf 0) (leaf 1)) 1 - Finsupp.single (node (leaf 1) (leaf 0)) 1

/-- `[x₀, x₁]^{s+1}` (left-normed) -/
noncomputable def cpow : ℕ → Tr →₀ K
  | 0 => comP
  | s + 1 => mulP (cpow s) comP

lemma ev_cpow {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (X : ℕ → V) :
    ∀ s, evalP μ X (cpow (K := K) s) = lpowE μ (μ (X 0) (X 1) - μ (X 1) (X 0)) s
  | 0 => by
    rw [cpow, lpowE, evalP_lc]; simp [comP, Tr.eval]
  | s + 1 => by
    rw [cpow, ev_mulP, ev_cpow μ X s, lpowE]
    congr 1
    rw [evalP_lc]; simp [comP, Tr.eval]

lemma commPow_iff {V : Type*} [AddCommGroup V] [Module K V] (μ : Mult K V) (s : ℕ) :
    CommPowId μ s ↔ IsIdent μ (cpow (K := K) s) := by
  constructor
  · intro h X; rw [ev_cpow]; exact h _ _
  · intro h x y
    have := h fun k => if k = 0 then x else y
    rw [ev_cpow] at this; simpa using this

/-- `P = ∑_t C(n,t) δ_t a^t b^{n−t} ∈ K[a][b]` -/
noncomputable def polyP (n : ℕ) (δ : ℕ → K) : Polynomial (Polynomial K) :=
  ∑ t ∈ Finset.range (n + 1), monomial (n - t) (C ((n.choose t : K) * δ t) * X ^ t)

lemma polyP_coeff (n : ℕ) (δ : ℕ → K) {e : ℕ} (he : e ≤ n) :
    (polyP n δ).coeff e = C ((n.choose (n - e) : K) * δ (n - e)) * X ^ (n - e) := by
  rw [polyP, finsetSum_coeff, Finset.sum_eq_single (n - e)]
  · rw [coeff_monomial, Finsupp.single_apply, if_pos (by omega)]
  · intro t ht hne; rw [coeff_monomial, Finsupp.single_apply, if_neg]; intro h; apply hne
    have := Finset.mem_range.1 ht; omega
  · intro h; exfalso; exact h (Finset.mem_range.2 (by omega))

/-- `b^{2ν} ∣ P` iff `δ_t = 0` whenever `n − t < 2ν` -/
lemma polyP_dvd_iff [CharZero K] (n ν : ℕ) (δ : ℕ → K) :
    X ^ (2 * ν) ∣ polyP n δ ↔ ∀ t ≤ n, n - t < 2 * ν → δ t = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h t ht hc
    have := h (n - t) hc
    rw [polyP_coeff n δ (by omega), show n - (n - t) = t by omega] at this
    have hX : (X : Polynomial K) ^ t ≠ 0 := pow_ne_zero _ X_ne_zero
    rcases mul_eq_zero.1 this with h1 | h1
    · rw [C_eq_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast (Nat.choose_pos ht).ne')
    · exact absurd h1 hX
  · intro h e he
    by_cases hen : e ≤ n
    · rw [polyP_coeff n δ hen, h (n - e) (by omega) (by omega)]; simp
    · rw [polyP, finsetSum_coeff]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [coeff_monomial, Finsupp.single_apply, if_neg]; have := Finset.mem_range.1 ht; omega

variable {n : ℕ} {f : Tr →₀ K} (hf : IsML n f) {δ : ℕ → K}
  (hsym : ∀ T ⊆ Finset.range n, CT f T = δ T.card)
include hf hsym

/-- **Corollary `cor:pionevar`**, (i): `f̃` is an identity of `𝔑_ν` iff `b^{2ν} ∣ P` -/
theorem cor_pionevar_ident [CharZero K] (ν : ℕ) [Fact (1 ≤ ν)] :
    IsIdent (Nnu K ν) f ↔ X ^ (2 * ν) ∣ polyP n δ := by
  rw [prop_piNF_A_nu hf (tnil ν) (fun e he => tnil_min he), polyP_dvd_iff]
  constructor
  · intro h t ht hc
    obtain ⟨T, hT⟩ : ((Finset.range n).powersetCard t).Nonempty :=
      Finset.powersetCard_nonempty.2 (by simpa using ht)
    obtain ⟨hTs, hTc⟩ := Finset.mem_powersetCard.1 hT
    rw [← hTc, ← hsym T hTs]; exact h T hTs (by omega)
  · intro h T hT hc
    rw [hsym T hT]
    exact h _ (by simpa using Finset.card_le_card hT) hc

/-- **Corollary `cor:pionevar`**: if `b^{2ν} ∣ P`, then `𝔑_ν ⊆ 𝔚` (every consequence of
(eq:anov), (eq:rc), `f̃` holds in `N_ν`), `𝔚` does not satisfy `[x,y]^s = 0` for `s < 2ν`, and
`c_N(𝔚) ≥ ∑_{i=1}^{2ν−1} C(N,i)` for `N ≥ 2ν` -/
theorem cor_pionevar [CharZero K] (ν : ℕ) [Fact (1 ≤ ν)] (hdiv : X ^ (2 * ν) ∣ polyP n δ) :
    (∀ g : Tr →₀ K, Cons {anovP, rcP, f} g → IsIdent (Nnu K ν) g) ∧
    (∀ s : ℕ, s + 1 < 2 * ν → ¬ Cons {anovP, rcP, f} (cpow s)) ∧
    (∀ N : ℕ, 2 * ν ≤ N → ∑ i ∈ Finset.Ico 1 (2 * ν), N.choose i ≤ codimV {anovP, rcP, f} N) := by
  have hgen : ∀ s ∈ ({anovP, rcP, f} : Set (Tr →₀ K)), IsIdent (Nnu K ν) s := by
    intro s hs
    rcases hs with rfl | rfl | rfl
    · exact anovP_ident (lem_NF_A _)
    · exact rcP_ident (lem_NF_A _)
    · exact (cor_pionevar_ident hf hsym ν).2 hdiv
  refine ⟨fun g hg => cons_sound _ hgen hg, fun s hs hc => ?_, fun N hN => ?_⟩
  · have := (commPow_iff _ s).2 (cons_sound _ hgen hc)
    rw [cor_pichain_comm] at this; omega
  · rw [← cor_pichain_codim (K := K) ν hN]
    exact codimN_le_codimV _ hgen N

end DNov
