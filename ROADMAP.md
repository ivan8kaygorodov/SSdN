# DNovLean — roadmap of the formalization of `02.S&SS_δ-Novikov.tex`

Toolchain: Lean/Mathlib `v4.36.0`. Rules: no `sorry`/`admit`/`axiom`; cited results = explicit
hypotheses. Status: ✅ done · 🟡 partial · ⬜ planned.

## §1 Preliminaries
| Paper | Lean | File | Status |
|---|---|---|---|
| definitions (ideals, simple, right powers, superalgebras, graded ideals, δ-Novikov (super)algebras), (eq:anov) | `IsIdeal`, `IsSimple`, `rpow`, `IsRightNil`, `Grading`, `IsGradedIdeal`, `IsSimpleSuper`, `IsDNov`, `IsDNovSuper`, `isDNovSuper_trivial_iff`, `anov_iff` | Basic | ✅ |
| `lem:rnil` (algebra and super versions) | `lem_rnil`, `lem_rnil_super` (via `common_kernel`, `not_le_sup_range`, `rightNil_of_list`) | Rnil | ✅ |
| `rem:apl` (A), (B) | `rem_apl_A`, `rem_apl_A'`, `rem_apl_B` | Basic | ✅ |
| `lem:op` | `lem_op` | Basic | ✅ |
| simple comm. assoc. ⇒ unital, invertible | `simple_comm_assoc_unital` | S2 | ✅ |
| `lem:NF` (A), (B) | `lem_NF_A`, `lem_NF_B` (𝓕 a field) | S2 | ✅ |
| `prop:S2` (A)–(E) | `prop_S2_A`, `prop_S2_A_table`, `prop_S2_A_d`, `prop_S2_B_der`, `prop_S2_B_aut`, `prop_S2_C`, `prop_S2_D`, `prop_S2_E` | S2 | ✅ |
| `rem:copies` (A), (C); `rem:lb` ((A1) ≅ 𝐒₂, anti-Novikov) | `rem_copies_A`, `rem_lb_iso`, `rem_lb_anov` | S2 | ✅ |
| `rem:copies` (B) (3-dim algebras of [akl25]: `𝐍₁₂ ≅ 𝐒₂ ⊕ K₀`, `𝐍₁₃ ≅ 𝐒₂ ⊕ ℂ`, with `√2`) | `rem_copies_B12`, `rem_copies_B13`, `prodMult` | Copies | ✅ |
| `rem:lb` uniqueness (proved without [lb22]) | `rc_of_simple`, `rem_lb_unique` | RemLb | ✅ |
| §1.3 root decomposition facts (1), (2); roots are linear; projections `π_κ` | `root_decomp`, `rs_linear`, `rs_invariant`, `proj_*`, `piR_comm` | Roots, Decomp, RootLemma | ✅ |
| §1.3 fact (3) common eigenvector | `exists_common_eigvec` | Rnil | ✅ |
| `lem:root` | `lem_root` | RootLemma | ✅ |
| `cor:roots` (A)–(C) | `cor_roots_A`, `cor_roots_B`, `cor_roots_C` | RootLemma | ✅ |
| `cor:roots` (D) | `cor_roots_D`, `cor_roots_D_zero` | Rnil | ✅ |
| §1.4 setting (`KeySet`), `E = ∑ κ(z₀)π_κ`, `N_y` | `KeySet`, `KeySet.E`, `KeySet.N`, `roots`, `sum_piR` | KeyLemma | ✅ |
| `lem:form` (A)–(C) | `lem_form_A`, `lem_form_B_nil`, `lem_form_B_comm`, `lem_form_C` ((C): "projections are polynomials in `R_{z₀}`" is replaced by what it is used for: ideals are `π_κ`-invariant, `ideal_piR`) | KeyLemma | ✅ |
| `lem:rho` | `lem_rho`, `l_N'`, `θ_eq` | KeyLemma | ✅ |
| `lem:key` | `lem_key` (char 0) | KeyLemma | ✅ |
| `prop:I` (A)–(C) | `prop_I_A_ideal`, `N_mem_I`, `prop_I_A_rnil`, `prop_I_B`, `prop_I_C` (quotient algebras: `QuotAlg`) | KeyLemma, QuotAlg | ✅ |

## §2 Simple finite-dimensional algebras and superalgebras
| Paper | Lean | File | Status |
|---|---|---|---|
| `lem:nov` (A), (B), simple Novikov ≅ ℂ | `lem_nov_A`, `lem_nov_B`, `lem_nov_simple`, `not_rightNil_of_simple` | DiagModel | ✅ |
| `lem:diag` | `diag_model` (abstract core), `lem_diag`, `scalar_of_semisimple` | DiagModel | ✅ |
| §2.2 root decomposition w.r.t. even right multiplications; roots graded | `PComm`, `prs`, `prsD`, `prs_decomp`, `prs_linear`, `prs_invariant`, `prs_graded`, `piS` | SRoots, SAlg | ✅ |
| `lem:sop` | `lem_sop`, `pcomm_even`, `odd_sq` | SAlg | ✅ |
| `lem:sroot` (main claim) | `lem_sroot` | SAlg | ✅ |
| `lem:sroot` ("in particular": graded ideals) | `lem_sroot_ideal` | ThmA | ✅ |
| `lem:snil` (homogeneous common eigenvector; right nilpotent ⇔ all roots zero) | `lem_snil_eigvec`, `lem_snil_rnil`, `lext` (the "nilpotent associative algebra" claim is used only through these consequences) | SAlg | ✅ |
| `prop:sI` (A), (B); super `lem:rho`, `lem:key` | `SKeySet`, `SKeySet.lem_rho`, `SKeySet.lem_key`, `prop_sI_A`, `prop_sI_A_rnil`, `prop_sI_B`, `ideal_piS`, `piS_part` | SKeyLemma | ✅ |
| `prop:sI` (C) (quotient) | `SKeySet.prop_sI_C` | SKeyLemma | ✅ |
| `thm:A` (+ algebra case, converse) | `thm_A` ([lpx19] = hypothesis `hlpx`, used only for `δ = 1`), `thm_A_alg` (no hypothesis), `thm_A_converse` | ThmA | ✅ |

## §3 Structure
| Paper | Lean | File | Status |
|---|---|---|---|
| `lem:psi` (A)–(D) | `lem_psi_A`, `lem_psi_B`, `lem_psi_C` (`φ : 𝔄 → 𝐍₀₆`), `lem_psi_D` | Bicom | ✅ |
| `prop:bicom` (A), (B), `thm:C` | `thm_C` (`RadB = ker Φ`, graded ideal ⊇ `𝔄₁`, right nilpotent, largest; `Φ : 𝔄 → 𝐍₀₆^r` multiplicative with kernel `Rad`), `rnil_graded_sub`, `nil_of_roots_zero` | Bicom | ✅ |
| `lem:dec` (A) (class ideals, direct sum, products zero), (B) (roots of `𝔅_C` are restrictions) | `clsB`, `clsB_ideal`, `clsBc_ideal`, `clsB_disjoint`, `clsB_sup`, `clsB_mul_zero`, `root_restrict`; sub-superalgebras `subGrading`, `isDNovSuper_sub`; direct sum over representatives `thm_B_decomp`; `𝔄₀` right nilpotent `A0_rootNull` + `rightNil_iff_rootNull`; hypotheses of `prop:sI` for `𝔅_λ`: `hB` | ThmB, SubSuper, ThmBFull | ✅ |
| `thm:B` (A) for one class, `δ ∉ {0,1}` (unique maximal graded ideal `𝓘 ⊇ 𝔅₁`, `𝔅/𝓘 ≅ ℂ` or `𝐒₂`) | `IsRep`, `clsC`, `classKey` (`SKeySet` on the class ideal), `thm_B_class` | ThmB | ✅ |
| `Rad(𝔄)` = largest right nilpotent graded ideal (any `δ`); r.n. ⇔ all roots vanish on the even part | `Rad`, `Rad_largest`, `rightNil_iff_rootNull`, `RootNull` | ThmB | ✅ |
| `thm:B`: representatives of classes, `𝔄₀` right nilpotent graded ideal, `𝓘_λ ⊆ Rad`, `𝔄₁ ⊆ Rad` (`δ ∉ {0,1}`) | `exists_rep`, `A0_rootNull`, `Icls_rootNull`, `thm_B_odd` | ThmB | ✅ |
| `thm:B` (B) structure, `δ ∉ {0,1}`: class projections `p_λ` multiplicative onto `𝔅_λ`, `x ∈ Rad ⇔ p_λ x ∈ 𝓘_λ ∀λ`, `Rad ∩ 𝔅_λ = 𝓘_λ`, `𝔅_λ/𝓘_λ ≅ ℂ or 𝐒₂` | `pC`, `pC_mul`, `Rad_iff`, `Rad_inf_Bc`, `thm_B_class` | ThmB | ✅ |
| `thm:B` (A) decomposition `𝔄 = 𝔄₀ ⊕ ⨁ 𝔅_λ` over a canonical system of representatives (`δ ≠ 0`); (B) `Rad = 𝔄₀ ⊕ ⨁ 𝓘_λ` (`δ ∉ {0,1}`) | `repOf`, `repSys`, `thm_B_decomp`, `thm_B_rad` | ThmBFull | ✅ |
| `thm:B` (B): explicit isomorphism `𝔄/Rad ≅ ∏_λ 𝔅_λ/𝓘_λ` (each `≅ ℂ` / `𝐒₂`) | `thm_B_quot`, `qMap`, `radEquiv` | RadQuot | ✅ |
| `lem:snov` (`ker λ` unique maximal graded ideal, right nilpotent, quotient `≅ ℂ`; [lpx19] = hypothesis `LPX`) | `lem_snov`, `snov_le_ker`, `snov_unit`; quotient superalgebras `quotGrading`, `isDNovSuper_quot`, `simpleSuper_quot` | SNov, QuotSuper | ✅ |
| `thm:B` (A) for `δ = 1` (class ideal `𝔄_λ`, unique maximal graded ideal, right nilpotent, `≅ ℂ`) | `thm_B_class_one`, `isRep_one` | ThmBOne | ✅ |

## §4 Semisimple
| Paper | Lean | File | Status |
|---|---|---|---|
| definitions (solvable, right nilpotent, nilpotent ideals, semisimple) | `dser`, `rpowI`, `npow`, `IsSolvableI`, `IsRightNilI`, `IsNilpotentI`, `IsSemisimpleS` | Semisimple | ✅ |
| `lem:ss` (A) | `lem_ss_A` | Semisimple | ✅ |
| `lem:ss` (B) | `lem_ss_B` (chain `I²=0 ⇒ nilpotent ⇒ r.n. ⇒ solvable`, last nonzero derived term) | Semisimple | ✅ |
| `lem:W` (A), (B) | `WAlg`, `lem_W_bicom`, `lem_W_noZeroSq`, `lem_W_sq` | WAlg | ✅ |
| `thm:D` (A) partial (`δ ∉ {0,1}`): semisimple ⇒ `Rad = 0`, `𝔄₁ = 0`, `𝔄₀ = 0` | `Rad_eq_bot_of_ss`, `thm_D_odd`, `rpowI_eq_map` (superseded by `thm_D_A`) | ThmD | ✅ |
| `prop:ss0` = `thm:D` (B), existence part (`δ = 0`: semisimple ⇒ `𝔄₁ = 0`, `𝔄 ≅ 𝐖_r(𝐕)`) | `prop_ss0`, `WAlgI`, `Theta` | SS0 | ✅ |
| `lem:ss` (C) | `lem_ss_C` (+ `mul_proj_left/right`, `proj_part`) | SemisimpleC | ✅ |
| `lem:W` (C) | `lem_W_C` (via `fW_iff`: `f_i` = nonzero idempotents `e` with `e𝐖 ⊆ Ke`) | WIso | ✅ |
| `thm:D` (A), `δ ∉ {0,1}`: semisimple ⇒ `𝔄₁ = 0`, `𝔄 = ⨁ 𝔅_λ`, each `𝔅_λ ≅ ℂ` or `𝐒₂` | `thm_D_A`, `isom_quot_bot`, `Isom.trans'` | ThmBFull | ✅ |
| `thm:D` (A) for `δ = 1` (with `LPX`) | `thm_D_A_one`, `mapB_rootNull` | ThmDOne | ✅ |
| `thm:D` converse: `ℂ`, `𝐒₂`, `𝐖_r(𝐕)` semisimple (+ `lem_ss_C` for sums) | `thm_D_converse`, `semi_of_simple`, `lem_W_semisimple` | WIso | ✅ |
| `rem:solv`/`rem:left` examples: `wv=w` bicommutative, solvable, not right nilpotent; `vw=w` δ-Novikov ∀δ, right nilpotent, not left nilpotent | `EwV_*`, `EvW_*`, `lpow` | Examples | ✅ |
| `rem:solv` (`δ ∉ {0,1}`): solvable graded ideals ⊆ Rad; semisimple ⇔ Rad = 0; solvable ⇒ Rad = 𝔄; right nilpotent ⇒ solvable; `rem:left`: left nilpotent ⇒ solvable | `solvable_le_Rad`, `ss_iff_Rad`, `solvable_Rad_top`, `solvable_of_rightNil`, `solvable_of_leftNil` | Solv, Examples | ✅ |
| `cor:min` (`δ ∉ {0,1}`), first part: `𝓘² = 𝓘`, `𝓘 ∩ Rad = 0`, `𝓘 ⊆ 𝔄₀`; `Rad` solvable | `cor_min_even`, `Rad_solvable`, `dser_mono` | Solv | ✅ |
| `cor:min` (`δ ∉ {0,1}`) complete: `𝓘 ⊆ 𝔄₀`, `𝓘 ≅ ℂ` or (`δ=−1`) `𝐒₂` | `cor_min`, `cor_min_iso_cls` | Solv | ✅ |
| `rem:solv` for `δ = 1` (with `LPX`): solvable graded ideals ⊆ Rad; semisimple ⇔ Rad = 0 | `solvable_le_Rad_one`, `ss_iff_Rad_one` | SolvOne | ✅ |
| `cor:min` for `δ = 1` (with `LPX`); `𝔄₁ ⊆ Rad` for `δ = 1`; generic minimal-ideal isomorphism | `cor_min_one`, `odd_le_Rad_one`, `min_iso_generic`, `comap_graded` | SolvOne, Solv | ✅ |
| `cor:min` for `δ = 0`: `𝓘 = ℂw ⊆ 𝔄₀`, `𝓘 ≅ ℂ` | `cor_min_zero` | MinBicom | ✅ |
| `prop:bicom` (C): `φ_i = λ_i e₁` on `𝔄_{λ_i}`, `φ_i(𝔄_{λ_j}) = 0` (`j ≠ i`) — image of `⨁𝔄_{λ_j}` is `ℂ^s` | `prop_bicom_C`, `left_mem_root`, `root_disjoint` | MinBicom | ✅ |
| `prop:bicom` (C): `𝔄₁ = 0` ⇒ `𝔄/⨁_{λ≠0}𝔄_λ` right nilpotent | `prop_bicom_C_quot`, `Bnz`, `dnov_of_odd_bot` | MinBicom | ✅ |

## §5 Arbitrary dimension
| Paper | Lean | File | Status |
|---|---|---|---|
| `lem:id1` ("in particular" = (eq:id1) on elements; (eq:id2)) | `lem_id1_elem`, `lem_id1_id2` (certificates by `scripts/idcert*.py`) | Identities | ✅ |
| `lem:id1` (eq:id3); `lem:id2` (eq:id4)–(eq:id6) | `lem_id1_id3`, `lem_id2_X`, `lem_id2_id4`, `lem_id2_Y`, `lem_id2_id6` (`lfold`); certificates by `scripts/mk_id2.py`, `scripts/t_id6.py` | Identities2 | ✅ |
| `lem:id3` (A), (B) | `lem_id3_A`, `lem_id3_B` | Identities | ✅ |

| super versions of `lem:id1`, `lem:id2`, `lem:id3` (B) (for homogeneous elements) | `sid1`, `sid2`, `sid3`, `sX`, `sY`, `s6`, `sid3B` (generated by `scripts/mk_sid.py`: one lemma per parity pattern); `slem_X`, `slem_Y`, `slem_id4`, `slem_id6`, `push_zero` | SIdentities_*, ThmE1 | ✅ |
| `lem:supercomm`; `𝔄² = 𝔄`; end of proof of `thm:E` | `odd_bot`, `sq_top`, `eq_zero_of_R3`, `supercomm_final` | SuperComm | ✅ |
| `thm:E`, case `δ ∉ {0,1,−1}` | `thm_E_generic` (`Icom`, `SC`) | ThmE2 | ✅ |
| `thm:E`, case `δ = 0` | `thm_E_zero` (`homog_span`) | ThmE0 | ✅ |
| super `lem:id3` (A); `lem:centroid` (even centroid elements are bijective); `T_{z,t}` in the centroid; `𝔄₁ = 0` for `δ = −1` | `sid3A`, `IsECent`, `ecent_bij`, `T_ecent`, `exists_even_T`, `J_bij`, `anov_odd_bot` | SIdentities_A, ThmEm1a | ✅ |
| `thm:E`, case `δ = −1`: centroid is a field, `Ψ : 𝔄 → 𝐍(K,d)` | `Cent`, `cent_isField`, `anov_simple` | ThmEm1b | ✅ |
| **`thm:E`** (all `δ ≠ 1`) and converse | `thm_E`, `thm_E_converse` | ThmE | ✅ |
| `rem:nov` (`ℂ[t]`, `f∘g = fg'`) | `rem_nov`, `derMult` | RemNov | ✅ |

## §6 Irreducible bimodules
| Paper | Lean | File | Status |
|---|---|---|---|
| bimodules via the split null extension; (eq:m1)–(eq:m4) and converse; (eq:m5); (eq:bm) | `splitExt`, `IsBimod`, `bimod_m1`–`bimod_m5`, `isBimod_of_m`, `bimod_bm` | Bimod | ✅ |
| `prop:UN`, Step 1 (`n_γ = 0`) and Step 2 (multiplication table); `η` acts as identity on generators | `n_zero`, `B1`–`B8`, `T1`, `T3`, `T5`, `T7`, `eta`, `l_eta`, `r_eta`, `eta_l`, `eta_r`, `eta_idem` | BimodN1, BimodN2, BimodN4 | ✅ |
| `prop:UN`: `U(𝔄) ≅ ℂ ⊕ M₂(𝓕)`; envelope `U(𝔄)` with universal property (bimodules = `U`-modules) | `Env`, `envLift`, `bimod_of_envHom`, `U_span`, `prop_UN`, `envIso` | Env, EnvN, EnvN2, EnvN3 | ✅ |
| `prop:bimodN` (direct sum of irreducibles; irreducibles = trivial or regular) | `prop_bimodN_sum`, `prop_bimodN_irred`, `PhiN`, `regular_irred` | BimodN3, BimodN4 | ✅ |
| Nullstellensatz step: irreducible module over finitely many commuting operators is 1-dim (`K` alg. closed, any dimension) | `irred_comm_one_dim` (Zariski's lemma from Mathlib) | OneDim | ✅ |
| `prop:bimodW` (A): irreducible bimodules over `𝐖_r(𝐕)` are `𝓜_i`, `𝓜^ℓ_μ`, `𝓜^r_ν` | `prop_bimodW_A` | BimodW, BimodW2 | ✅ |
| `prop:bimodW` (B): regular `𝐖_r(𝐕)` (`𝐕 ≠ 0`) is not a sum of irreducibles | `prop_bimodW_B` | BimodW3 | ✅ |
| `prop:bimodW`: the three families are bimodules and pairwise non-isomorphic; converse of (eq:bm) | `famI_bimod`, `famL_bimod`, `famR_bimod`, `fam_distinct`, `isBimod0_of_bm` | BimodW4 | ✅ |
| `prop:sbimod` (A), (B), (C) | `sGrading`, `sbimod_iff`, `sbimod_irred`, `sbimod_sum`, `sSupIndep_union` | SBimod | ✅ |
| `thm:F` (A) = `prop:bimodN`; (B) = `prop:bimodW`; (C) for `𝐍(𝓕,d)` | `thm_F_C`, `thm_F_C_irred`, `isBimod_res`, `decomp_map` | ThmF | ✅ |
| `thm:F` (A) for `𝐒₂` (transport along `𝐒₂ ≅ 𝐍(ℂ,1)`); remark `r(e₊−e₋)=0` | `bimod_transport`, `thm_F_A_S2_sum`, `thm_F_A_S2_irred`, `rem_S2_r` | ThmFS2 | ✅ |

## §7 Polynomial identities
| Paper | Lean | File | Status |
|---|---|---|---|
| monomials, `h(w)`, `m_k(w)`, `P_w`, `Q_w`, `p(w)`, `q(w)`; `lem:pigenF` | `Tr`, `hd`, `mm`, `cP`, `cQ`, `pp`, `qq`, `lem_pigenF` | PI | ✅ |
| `T_w`, `T'_w`, `σ(w)`; `∑ m_k = n−1`; `p = (n−1−|T_w|)/2`, `q = (n−|T'_w|)/2`; `{T_w,T'_w} = {σ, σ∪{h}}` | `Tw`, `Tw'`, `sig`, `sum_mm`, `pp_card`, `qq_card`, `sig_iff` | PI2 | ✅ |
| `prop:piNF` (A) | `prop_piNF_A` (Möbius inversion `mobius`) | PI3 | ✅ |
| `prop:piNF` (A) via `ν`; (B) same identities as `𝐒₂`; (B) variety (with [ks26, Thm 6] as hypothesis `ks6`); (C) identity (eq:L2nu) | `prop_piNF_A_nu`, `prop_piNF_A_nonnil`, `prop_piNF_B`, `prop_piNF_B_variety`, `prop_piNF_L2nu`, `ident_iso` | PI4 | ✅ |
| `prop:piW`: (eq:piWval), (A), (B); variety (with [dit11] as hypothesis `DIT`) | `piWval`, `prop_piW_A`, `prop_piW_B`, `prop_piW_variety` | PIW, ThmG | ✅ |
| `thm:G` (algebra parts) | `thm_G` | ThmG | ✅ |
| `thm:G` (superalgebra parts, via [ks26, Lemma 25] and Grassmann envelopes) | | | ⬜ |
| `prop:ks` (B) (monomial with given `h`, `σ`); image `C(P_n) = 𝒱_n` (core of [ks26, Thm 9]); `dim 𝒱_n = 2^n − 2`; codimension as `dim` of the range of the evaluation map | `ksMon`, `ksMon_sig`, `image_eq_Vn`, `finrank_Vn`, `evMap`, `codim` | PIks, PIcod–PIcod5 | ✅ |
| `prop:piNF` (C): dimension of the multilinear part of the relatively free algebra (`2^n−2`, resp. `∑_{i<2ν} C(n,i) − 1`) | `prop_piNF_C_codim`, `codim_NF_nonnil`, `finrank_map_eq_of_ker` | PIcod5–PIcod8 | ✅ |
| `cor:pichain`: codimensions (for `N ≥ 2ν`), `𝔑_ν ⊊ 𝔑_{ν+1}`, identities of all `𝔑_ν` hold in `𝐒₂`, `[x,y]^s = 0` iff `s ≥ 2ν` (proved directly) | `cor_pichain_codim`, `cor_pichain_incl`, `cor_pichain_strict`, `cor_pichain_S2`, `cor_pichain_comm`, `commPow_NF` | PIchain | ✅ |
| `cor:pibicom`: codimensions `c_n(𝐒₂) = c_n(𝐖_r(𝐕)) = 2^n − 2` | `cor_pibicom_codim`, `codim_W`, `imageW_eq` | PIbicom | ✅ |
| T-ideals: free nonassociative algebra, substitutions, consequences, soundness | `mulP`, `subst`, `Cons`, `cons_sound`, `ev_mulP`, `ev_subst` | Tideal | ✅ |
| `prop:piNF` (C): every multilinear identity of `𝐍(𝓕,d)` (`d^ν=0`) is a consequence of (eq:anov),(eq:rc),(eq:L2nu) (given [ks26, Thm 6] as `ksT`); `prop:ks` (C) in consequence form | `prop_piNF_C_cons`, `span_L2nu`, `cons_ln`, `wS_cons`, `ks_C_cons` | Tcons, Tthm | ✅ |
| `cor:pionevar` (for the full linearization `f̃` and its polynomial; the passage `f ↦ f̃` is [ks26, Prop. 21]); `P_n` finite-dimensional; codimensions of varieties | `cor_pionevar`, `cor_pionevar_ident`, `polyP_dvd_iff`, `Pn_fd`, `codimV`, `codimN_le_codimV` | PnFin, PIone | ✅ |
| cocharacters in `prop:ks` (E), `cor:pichain`, `cor:pibicom` (need Specht modules / Young's rule, absent from Mathlib) | | | ⬜ |
| cocharacters / codimensions (`cor:pichain`, `cor:pibicom`, dimensions in `prop:piNF` (C)) | needs Specht modules / Young's rule (not in Mathlib) and free algebras | | ⬜ |


## Status of §1–§4 (2026-12-25)
All statements of §1–§4 are formalized (no `sorry`, standard axioms only), except the uniqueness claim of `rem:lb`, which rests on the cited classification [lb22] whose algebras (A2)–(A5) are not given in the paper. Cited results used as explicit hypotheses: [lpx19] (`LPX`, for δ = 1).

## Bridge to S2Lean (2026-12-25)

* [ks26, Theorem 6] — `ksT_proved`, `ks6_proved` (`DNov/Bridge.lean`, from `S2Paper.identB`).
* Over `ℂ`, without the hypothesis: `prop_piNF_B_variety_C`, `prop_piNF_C_cons_C`, `ks_C_cons_C`,
  `thm_G_C` (only `DIT` remains) — `DNov/BridgeApps.lean`.
* `thm:G`, superalgebra part: `thm_G_super_A` (`𝐍(𝓕,d) ⊗ G` generates the anti-Novikov
  superalgebras), `thm_G_super_B` (`𝐖_r(𝐕) ⊗ G` generates the bicommutative superalgebras, with
  `DIT`) — `DNov/BridgeSuper.lean`.
* `cor:pionevar` for the one-variable `f` itself: `ident_Nnu_of_dvd`, `cor_pionevar_f`,
  `cor_pionevar_paper` — `DNov/BridgeOne.lean` (no linearization: embedding
  `𝐍(ℂ[t]/(t^ν), t) ↪ 𝐍(ℂ[s]/(s^{2ν}), 1)`).
* [dit11] (form used in `prop:piW`): `dit_proved` — `DNov/Dit.lean`; unconditional
  `prop_piW_variety'`, `thm_G_full`, `thm_G_super_B'` — `DNov/DitApps.lean`.
* `prop:ks` (E), cocharacter: `map_cons_eq_TAN`, `prop_ks_E_cochar`, `prop_ks_E_young` — `DNov/BridgeCochar.lean`.
* Cocharacters: `cochar_eq_card` (`CocharGen`), `cor_pichain_cochar`, `cor_pichain_young` (`CocharChain`), `cochar_bicom`, `cor_pibicom_cochar`, `cor_pibicom_young` (`CocharBicom`).
