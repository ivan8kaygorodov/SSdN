# DNovLean — a Lean 4 formalization of *Simple and semisimple δ-Novikov algebras and superalgebras*

[![Build and audit](https://github.com/ivan8kaygorodov/DNovLean/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan8kaygorodov/DNovLean/actions/workflows/ci.yml)

This repository is a Lean 4 + Mathlib formalization of the paper

> I. Kaygorodov,
> *Simple and semisimple δ-Novikov algebras and superalgebras*.

The paper has 54 labelled statements (§1–§7). All of them are formalized completely. Results that the paper cites are explicit
hypotheses of the Lean theorems, never `axiom`s. The project contains no `sorry`, `admit` or
`axiom`.

Русская версия: [README.ru.md](README.ru.md).

## Build

Requirements: [elan](https://github.com/leanprover/elan), git, about 8 GB of disk space for the Mathlib cache.

```bash
git clone https://github.com/ivan8kaygorodov/DNovLean.git && cd DNovLean
lake exe cache get      # download prebuilt Mathlib v4.36.0 (a few minutes)
lake build              # build all 99 modules
```

The project depends on [S2Lean](https://github.com/ivan8kaygorodov/S2Lean) (the formalization of
[ks26], pinned to a commit in `lakefile.toml`); `lake` downloads and builds it automatically.

Versions: Lean `v4.36.0` (`lean-toolchain`), Mathlib `v4.36.0` (`lakefile.toml`, `lake-manifest.json`).
On Windows a parallel build may stop with `failed to read file '….olean'`. This is a file-system or
memory hiccup, not a code error: run `lake build` again and it continues where it stopped.

## Check it yourself

```bash
lake env lean Audit.lean > axioms_audit.txt          # 379 × #print axioms
grep -rnwE "sorry|admit" DNov DNov.lean                # no output
grep -rnE "^axiom " DNov DNov.lean                     # no output
```

Expected result: 337 declarations depend only on `[propext, Classical.choice, Quot.sound]`, 39 on
`[propext, Quot.sound]`, and 3 on no axioms. No other axioms occur (in particular no `sorryAx` and
no `Lean.ofReduceBool`). The reference output is `axioms_audit.txt`. The GitHub Actions workflow
in `.github/workflows/ci.yml` repeats the build and the audit on every push.

The folder `scripts/` contains the Python/SymPy programs that produced the certificates for the
identities of §5 (`linear_combination` coefficients over `ℚ(δ)`, including the super versions, one
lemma per parity pattern). They are not needed to build the project.

## Layout

```
DNovLean/
├── lakefile.toml, lean-toolchain, lake-manifest.json
├── DNov.lean             root module, imports every module
├── Audit.lean            axiom audit (379 × #print axioms), ordered by sections of the paper
├── axioms_audit.txt      reference output of the audit
├── ROADMAP.md            statement-by-statement correspondence with the paper
├── DNov/                 99 modules
└── scripts/              certificate-producing computations (optional)
```

The model:
* An algebra is a vector space `V` over a field `K` with a multiplication `μ : Mult K V := V →ₗ V →ₗ V`;
  a superalgebra carries a `Grading μ` (`part 0`, `part 1`). `IsDNov δ μ` and `IsDNovSuper δ G` are
  the identities (eq:dnov), (eq:rc) and their super versions.
* §1–§4 work over an algebraically closed field of characteristic 0 where the paper does; §5 works
  in arbitrary dimension over any field of characteristic 0; §6 uses bimodules defined through the
  split null extension; §7 uses nonassociative monomials `Tr` (binary trees), polynomials
  `Tr →₀ K`, and T-ideals (`Cons`).

## Where to find the statements of the paper

All declarations live in the namespace `DNov`; `ROADMAP.md` lists every statement with its Lean names.

| Section | Statements | Modules |
|---|---|---|
| §1–§2 | `lem:rnil`, `rem:apl`, `lem:op`, `lem:NF`, `prop:S2`, `rem:copies`, `rem:lb`, roots, `lem:form`, `lem:rho`, `lem:key`, `prop:I`, `lem:nov`, `lem:diag` | `Basic`, `Rnil`, `S2`, `Copies`, `Roots`, `RootLemma`, `KeyLemma`, `DiagModel`, `QuotAlg` |
| §3 | `lem:sop`, `lem:sroot`, `lem:snil`, `prop:sI`, `thm:A`, `lem:dec`, `lem:snov`, `thm:B` | `SAlg`, `SRoots`, `SKeyLemma`, `SubSuper`, `QuotSuper`, `ThmA`, `Decomp`, `SNov`, `ThmB`, `ThmBOne`, `ThmBFull`, `RadQuot` |
| §4 | `lem:psi`, `prop:bicom`, `thm:C`, `lem:ss`, `lem:W`, `prop:ss0`, `thm:D`, `rem:solv`, `rem:left`, `cor:min` | `Bicom`, `MinBicom`, `Semisimple`, `SemisimpleC`, `WAlg`, `WIso`, `SS0`, `ThmD`, `ThmDOne`, `Solv`, `SolvOne`, `Examples` |
| §5 | `lem:id1`–`lem:id3` (and super versions), `lem:centroid`, `lem:supercomm`, `thm:E`, `rem:nov` | `Identities`, `Identities2`, `SIdentities_*`, `SuperComm`, `ThmE0`, `ThmE1`, `ThmE2`, `ThmEm1a`, `ThmEm1b`, `ThmE`, `RemNov` |
| §6 | bimodules, `prop:UN` (the envelope `U(𝐍(𝓕,d)) ≅ K ⊕ M₂(𝓕)`), `prop:bimodN`, `prop:bimodW`, `prop:sbimod`, `thm:F` | `Bimod`, `BimodN1`–`BimodN4`, `Env`, `EnvN`–`EnvN3`, `OneDim`, `BimodW`–`BimodW4`, `SBimod`, `ThmF`, `ThmFS2` |
| §7 | `prop:ks` (B), `lem:pigenF`, `prop:piNF` (A)–(C), `cor:pichain`, `cor:pionevar`, `prop:piW`, `cor:pibicom`, `thm:G` | `PI`–`PI4`, `PIW`, `ThmG`, `PIks`, `PIcod`–`PIcod8`, `PIchain`, `PIbicom`, `Tideal`, `Tcons`, `Tthm`, `PnFin`, `PIone`, `Bridge`, `BridgeApps`, `BridgeSuper`, `BridgeOne`, `Dit`, `DitApps`, `BridgeCochar`, `CocharGen`, `CocharChain`, `CocharBicom`, `RemLb` |

Main theorems: `thm_A`, `thm_B_class`, `thm_B_quot`, `thm_C`, `thm_D_A`, `thm_E`, `thm_E_converse`,
`prop_UN`, `prop_bimodN_sum`, `prop_bimodN_irred`, `prop_bimodW_A`, `prop_bimodW_B`, `thm_F_C`,
`lem_pigenF`, `prop_piNF_A_nu`, `prop_piNF_B`, `prop_piNF_C_codim`, `prop_piNF_C_cons`,
`cor_pichain_codim`, `cor_pichain_comm`, `cor_pionevar`, `prop_piW_A`, `cor_pibicom_codim`, `thm_G`, `thm_G_C`, `thm_G_super_A`, `thm_G_super_B`.

## Cited results (hypotheses, not axioms)

| Hypothesis | Cited result | Used in |
|---|---|---|
| Young's rule `hY` | `χ_{M_k} = ∑_{j ≤ min(k,n−k)} χ_{(n−j,j)}` (classical; Mathlib has no Specht modules) | `prop_ks_E_young`, `cor_pichain_young`, `cor_pibicom_young` |
| `LPX K` | [lpx19]: a simple finite-dimensional Novikov superalgebra has zero odd part | the case `δ = 1` of §3–§4 (`lem_snov`, `thm_B_class_one`, `thm_D_A_one`, `cor_min_one`, …) |

Several results that the paper cites are proved in Lean instead:
* the uniqueness in `rem:lb` (the paper uses the classification [lb22, Proposition 2.10]):
  `rem_lb_unique` — a simple two-dimensional anti-pre-Lie algebra is right-commutative
  (`rc_of_simple`, an explicit polynomial certificate in a basis `c, d` with `cd − dc = c`), hence
  anti-Novikov, hence `𝐒₂` by Theorem A;
* the cocharacters: `prop_ks_E_cochar` (from S2Lean), `cor_pichain_cochar`
  (`χ_N(𝔑_ν) = ∑_{i=1}^{2ν−1} χ_{M_{N−i}}`), `cochar_bicom`, `cor_pibicom_cochar` (equal cocharacters),
  computed as traces of the `S_n`-action through the coordinates `C_T` and `C_I` (`cochar_eq_card`);
  the decompositions into `χ_{(n−j,j)}` use Young's rule as a hypothesis;
* [dit11] in the form used in `prop:piW` (in a bicommutative algebra, multilinear monomials with
  the same `I(w)` coincide): `dit_proved` in `DNov/Dit.lean`, by a canonical form
  `a₁(a₂(⋯(a_{p-1}((a_p b₁)⋯b_q))))` and the commutativity of `B²`. Hence `prop_piW_variety'`,
  `thm_G_full`, `thm_G_super_B'` have no hypotheses;
* [ks26, Theorem 6] (the identities of `𝐒₂` are the consequences of (eq:anov) and (eq:rc)) is
  imported from the companion project [S2Lean](https://github.com/ivan8kaygorodov/S2Lean)
  (`S2Paper.identB`) through the bridge `DNov/Bridge.lean` (`ksT_proved`, `ks6_proved`). Over `ℂ`
  this makes `prop_piNF_B_variety_C`, `prop_piNF_C_cons_C`, `ks_C_cons_C` unconditional; the
  general-field versions keep the hypotheses `ks6`/`ksT`;
* the superalgebra part of `thm:G` (`thm_G_super_A`, `thm_G_super_B` in `DNov/BridgeSuper.lean`)
  uses Grassmann envelopes and Lemma `lem:twist` from S2Lean;
* `cor:pionevar` is proved for the one-variable `f` itself (`cor_pionevar_f`, `cor_pionevar_paper`,
  `DNov/BridgeOne.lean`), with the polynomial `ιE(f)` of S2Lean; instead of the full linearization
  the proof embeds `𝐍(ℂ[t]/(t^ν), t)` into `𝐍(ℂ[s]/(s^{2ν}), 1)` by `t ↦ s²`;
* `prop:ks` (B) (a monomial with prescribed `h(w)`, `σ(w)`) and the combinatorial core of
  [ks26, Theorem 9] (the image of `f ↦ (C_T(f))_T` is `{φ : φ([n]) = 0, ∑(−1)^{|T|}φ(T) = 0}`);
* the criterion "`[x,y]^s = 0` in `𝔑_ν` iff `s ≥ 2ν`", proved by a direct computation instead of
  [ks26, Corollary 20];
* the Nullstellensatz step of `prop:bimodW` (an irreducible module over finitely many commuting
  operators over an algebraically closed field is one-dimensional, in any dimension), from
  Zariski's lemma in Mathlib;
* the consequence part of `prop:piNF` (C) avoids [ks26, Lemma 8]: the needed monomials begin with
  a left-normed chain of length `≥ 2ν` and are substitution instances of (eq:L2nu).

## Statistics

99 modules, about 26 000 lines, 379 declarations in the audit.

## License

Copyright 2026 Ivan Kaygorodov.
Licensed under the [Apache License 2.0](LICENSE), the same license as Mathlib.
