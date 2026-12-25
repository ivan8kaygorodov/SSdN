# DNovLean — формализация статьи о простых и полупростых δ-новиковых алгебрах и супералгебрах в Lean 4

[![Build and audit](https://github.com/ivan8kaygorodov/DNovLean/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan8kaygorodov/DNovLean/actions/workflows/ci.yml)

Формализация статьи «Simple and semisimple δ-Novikov algebras and superalgebras» (I. Kaygorodov)
в Lean 4 + Mathlib.

В статье 54 помеченных утверждения (§1–§7), все они формализованы полностью. Цитируемые результаты входят в теоремы явными гипотезами, а не
аксиомами. В проекте нет `sorry`, `admit` и `axiom`.

English version: [README.md](README.md).

## Сборка

Требования: [elan](https://github.com/leanprover/elan), git, около 8 ГБ на диске под кэш Mathlib.

```bash
git clone https://github.com/ivan8kaygorodov/DNovLean.git && cd DNovLean
lake exe cache get      # скачать готовые .olean Mathlib v4.36.0
lake build              # собрать все 99 модулей
```

Проект зависит от [S2Lean](https://github.com/ivan8kaygorodov/S2Lean) (формализация [ks26],
закреплена на коммите в `lakefile.toml`); `lake` скачивает и собирает его сам.

Версии: Lean `v4.36.0`, Mathlib `v4.36.0`. Если на Windows параллельная сборка падает с
`failed to read file '….olean'`, достаточно ещё раз запустить `lake build`.

## Аудит аксиом

```bash
lake env lean Audit.lean > axioms_audit.txt          # 379 × #print axioms
grep -rnwE "sorry|admit" DNov DNov.lean                # пусто
grep -rnE "^axiom " DNov DNov.lean                     # пусто
```

Ожидаемый результат: 337 объявлений зависят только от `[propext, Classical.choice, Quot.sound]`,
39 — от `[propext, Quot.sound]`, 3 — ни от каких аксиом. Других аксиом (в частности `sorryAx` и
`Lean.ofReduceBool`) нет. Эталонный вывод — `axioms_audit.txt`; GitHub Actions повторяет сборку и
аудит при каждом push.

Папка `scripts/` содержит программы Python/SymPy, которые нашли сертификаты для тождеств §5
(коэффициенты `linear_combination` над `ℚ(δ)`, включая суперверсии — по одной лемме на набор
чётностей). Для сборки они не нужны.

## Соответствие статье

Все объявления лежат в пространстве имён `DNov`; построчное соответствие — в `ROADMAP.md`, главные
теоремы по разделам — в `Audit.lean`.

| Раздел | Утверждения | Модули |
|---|---|---|
| §1–§2 | `lem:rnil`, `rem:apl`, `lem:op`, `lem:NF`, `prop:S2`, `rem:copies`, `rem:lb`, корни, `lem:form`, `lem:rho`, `lem:key`, `prop:I`, `lem:nov`, `lem:diag` | `Basic`, `Rnil`, `S2`, `Copies`, `Roots`, `RootLemma`, `KeyLemma`, `DiagModel`, `QuotAlg` |
| §3 | `lem:sop`, `lem:sroot`, `lem:snil`, `prop:sI`, `thm:A`, `lem:dec`, `lem:snov`, `thm:B` | `SAlg`, `SRoots`, `SKeyLemma`, `SubSuper`, `QuotSuper`, `ThmA`, `Decomp`, `SNov`, `ThmB`, `ThmBOne`, `ThmBFull`, `RadQuot` |
| §4 | `lem:psi`, `prop:bicom`, `thm:C`, `lem:ss`, `lem:W`, `prop:ss0`, `thm:D`, `rem:solv`, `rem:left`, `cor:min` | `Bicom`, `MinBicom`, `Semisimple`, `SemisimpleC`, `WAlg`, `WIso`, `SS0`, `ThmD`, `ThmDOne`, `Solv`, `SolvOne`, `Examples` |
| §5 | `lem:id1`–`lem:id3` (и суперверсии), `lem:centroid`, `lem:supercomm`, `thm:E`, `rem:nov` | `Identities`, `Identities2`, `SIdentities_*`, `SuperComm`, `ThmE0`–`ThmE2`, `ThmEm1a`, `ThmEm1b`, `ThmE`, `RemNov` |
| §6 | бимодули, `prop:UN` (`U(𝐍(𝓕,d)) ≅ K ⊕ M₂(𝓕)`), `prop:bimodN`, `prop:bimodW`, `prop:sbimod`, `thm:F` | `Bimod`, `BimodN1`–`BimodN4`, `Env`, `EnvN`–`EnvN3`, `OneDim`, `BimodW`–`BimodW4`, `SBimod`, `ThmF`, `ThmFS2` |
| §7 | `prop:ks` (B), `lem:pigenF`, `prop:piNF` (A)–(C), `cor:pichain`, `cor:pionevar`, `prop:piW`, `cor:pibicom`, `thm:G` | `PI`–`PI4`, `PIW`, `ThmG`, `PIks`, `PIcod`–`PIcod8`, `PIchain`, `PIbicom`, `Tideal`, `Tcons`, `Tthm`, `PnFin`, `PIone`, `Bridge`, `BridgeApps`, `BridgeSuper`, `BridgeOne`, `Dit`, `DitApps`, `BridgeCochar`, `CocharGen`, `CocharChain`, `CocharBicom`, `RemLb` |

## Цитируемые результаты (гипотезы, а не аксиомы)

| Гипотеза | Результат | Где используется |
|---|---|---|
| правило Юнга `hY` | `χ_{M_k} = ∑_{j ≤ min(k,n−k)} χ_{(n−j,j)}` (классика; в Mathlib нет модулей Шпехта) | `prop_ks_E_young`, `cor_pichain_young`, `cor_pibicom_young` |
| `LPX K` | [lpx19]: у простой конечномерной новиковой супералгебры нечётная часть нулевая | случай `δ = 1` в §3–§4 |

[ks26, Theorem 6] импортирована из соседнего проекта
[S2Lean](https://github.com/ivan8kaygorodov/S2Lean) (`S2Paper.identB`) через мост
`DNov/Bridge.lean` (`ksT_proved`, `ks6_proved`); над `ℂ` следствия безусловны
(`prop_piNF_B_variety_C`, `prop_piNF_C_cons_C`, `ks_C_cons_C`, `thm_G_C`), над произвольным полем
гипотезы `ks6`/`ksT` остаются. Суперчасть `thm:G` (`thm_G_super_A`, `thm_G_super_B`,
`DNov/BridgeSuper.lean`) использует оболочки Грассмана и `lem:twist` из S2Lean. `cor:pionevar`
доказано для самого `f` от одной переменной (`cor_pionevar_f`, `cor_pionevar_paper`,
`DNov/BridgeOne.lean`) с многочленом `ιE(f)` из S2Lean; вместо полной линеаризации используется
вложение `𝐍(ℂ[t]/(t^ν), t) → 𝐍(ℂ[s]/(s^{2ν}), 1)`, `t ↦ s²`.

[dit11] в форме, используемой в `prop:piW` (в бикоммутативной алгебре мультилинейные мономы с
одинаковым `I(w)` совпадают), доказана: `dit_proved` в `DNov/Dit.lean` (каноническая форма
`a₁(a₂(⋯(a_{p-1}((a_p b₁)⋯b_q))))` и коммутативность `B²`). Поэтому `prop_piW_variety'`,
`thm_G_full`, `thm_G_super_B'` безусловны.

Кохарактеры формализованы: `prop_ks_E_cochar` (из S2Lean), `cor_pichain_cochar`
(`χ_N(𝔑_ν) = ∑_{i=1}^{2ν−1} χ_{M_{N−i}}`), `cochar_bicom`, `cor_pibicom_cochar` (кохарактеры равны) —
как следы действия `S_n` через координаты `C_T` и `C_I` (`cochar_eq_card`); разложения по
`χ_{(n−j,j)}` используют правило Юнга как гипотезу.

Единственность в `rem:lb` (в статье — по классификации [lb22]) доказана напрямую:
`rem_lb_unique` — простая двумерная анти-пре-Ли алгебра правокоммутативна (`rc_of_simple`, явный
полиномиальный сертификат в базисе `c, d` с `cd − dc = c`), значит, анти-новикова, значит, `𝐒₂` по
теореме A.

Вместо ссылок в Lean доказаны: `prop:ks` (B) и комбинаторное ядро [ks26, Theorem 9]; критерий
`[x,y]^s = 0` в `𝔑_ν` (вместо [ks26, Corollary 20]); шаг с теоремой Гильберта о нулях в
`prop:bimodW` (через лемму Зарисского из Mathlib); часть `prop:piNF` (C) о следствиях — без
[ks26, Lemma 8].

## Статистика

99 модулей, около 26 000 строк, 379 объявлений в аудите.

## Лицензия

Copyright 2026 Ivan Kaygorodov. Лицензия [Apache License 2.0](LICENSE), как у Mathlib.
