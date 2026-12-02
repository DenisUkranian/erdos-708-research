# Задача Эрдёша 708. Смешанные цены и покрытие кофакторов

Полная асимптотика остаётся открытой. Ниже перечислены доказанные режимы. Сравнение шарниров даёт двойственную оценку 2n+o(M), а при положительной плотности округление дробного покрытия стоит o(n). Результат о двух старших множителях доказывает целочисленную оценку 2n напрямую при любой плотности.

| Результат | Полное доказательство | Lean |
| --- | --- | --- |
| Весь диапазон лёгких цен до 1/2 вместе с единичными, с произвольным растущим малым ядром. Также полоса близких к единице при нижнем пороге лёгких цен | [FullMixedCore_RU.md](../FullMixedCore_RU.md) | [FullMixedCore.lean](../FullMixedCore.lean) |
| Любые лёгкие цены до 1/2 вместе с единичными. Полоса около единицы при ненулевом нижнем пороге лёгких цен | [UnitMixedBudget_RU.md](../UnitMixedBudget_RU.md) | [UnitMixedBudget.lean](../UnitMixedBudget.lean) |
| Произвольное растущее малое ядро для смеси при явном допустимом максимуме лёгкой цены | [MixedCoreCap_RU.md](../MixedCoreCap_RU.md) | [MixedCoreCap.lean](../MixedCoreCap.lean) |
| Внешние цены от 511/1026 и произвольное малое ядро | [BelowHalfWide_RU.md](../BelowHalfWide_RU.md) | [BelowHalfWide.lean](../BelowHalfWide.lean) |
| Лёгкие цены из [1/3, 1/3+1/75000] и тяжёлые от 5/6 | [MixedThirdFiveSixths_RU.md](../MixedThirdFiveSixths_RU.md) | [MixedThirdFiveSixths.lean](../MixedThirdFiveSixths.lean), [MixedThirdBand.lean](../MixedThirdBand.lean) |
| Точное покрытие 2n при p>M^(1/8), q≥M^0.48, pq≥M^(3/4) для двух старших простых множителей каждой строки с учётом повторений | [ColoredProfiles_RU.md](../ColoredProfiles_RU.md) | [ColoredProfiles.lean](../ColoredProfiles.lean) |
| Концентрация нагрузки произвольного блока очень малых цен | [ConcentratedPrices_RU.md](../ConcentratedPrices_RU.md) | [ConcentratedPrices.lean](../ConcentratedPrices.lean) |
| Смешанный режим при малых допустимых моментах троек и четвёрок | [TripleInteraction_RU.md](../TripleInteraction_RU.md) | [TripleInteraction.lean](../TripleInteraction.lean) |
| Точные ограничения на оптимальные цены из направленной производной двойственной цели, совместное округление | [OptimalPath_RU.md](../OptimalPath_RU.md), [CoupledPrices_RU.md](../CoupledPrices_RU.md) | [OptimalPath.lean](../OptimalPath.lean), [CoupledPrices.lean](../CoupledPrices.lean) |

В UnitMixedBudget.lean конечная проверка на всём непрерывном диапазоне сведена к 480 рациональным знакам в базисе Бернштейна. Независимый точный пересчёт доступен в unit_bernstein.py. В Lean проверяются конечные неравенства, константы и локальная алгебра. Арифметические сравнения интервалов, шаги линейного решета и предельные переходы даны письменно. Все файлы рассчитаны на Lean 4.30.0.

Для общих смешанных результатов выполните

    lean UnitMixedBudget.lean
    python unit_bernstein.py
    lean FullMixedCore.lean
    python core_full_certificate.py

Для сертификата границы 511/1026 сначала скомпилируйте зависимость

    lean -o RootedMixedFull.olean RootedMixedFull.lean
    LEAN_PATH=. lean BelowHalfWide.lean
