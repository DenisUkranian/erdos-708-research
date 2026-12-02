# Задача Эрдёша 708. Доказательства и проверки

В записях ниже сравниваются канонический интервал `[1,M]` и произвольный сдвиг длины `M`. Двойственная нагрузка числа равна сумме его простых валюаций с ценами от 0 до 1. Полная асимптотика задачи остаётся открытой.

| Результат | Доказательство | Проверка Lean |
| --- | --- | --- |
| Все внешние ненулевые цены от 1/2 с произвольными ценами на простых до \(M^{o(1)}\) | [SubpowerCore_RU.md](../SubpowerCore_RU.md), [RootedMixedFull_RU.md](../RootedMixedFull_RU.md) | [GrowingCore.lean](../GrowingCore.lean), [RootedMixedFull.lean](../RootedMixedFull.lean) |
| Количественные ограничения на оставшийся смешанный случай | [RemainingPrices_RU.md](../RemainingPrices_RU.md) | Использует два сравнения с малым ядром |
| Все ненулевые цены от 1/2 на произвольном носителе, с произвольными ценами на фиксированном конечном наборе простых | [FixedCore_RU.md](../FixedCore_RU.md), [RootedMixedFull_RU.md](../RootedMixedFull_RU.md) | [RootedMixedFull.lean](../RootedMixedFull.lean), [MixedHalfOverlap.lean](../MixedHalfOverlap.lean) |
| При взвешенной обратной массе от 1.263 двойственная цель не превосходит 2n − M/4000 + o(M). Цены и сдвиги произвольны | [MassThreshold_RU.md](../MassThreshold_RU.md) | [MassThreshold.lean](../MassThreshold.lean) |
| Все положительные цены от 0.605 вне малого ядра | [SplitTriangle_RU.md](../SplitTriangle_RU.md) | [SplitTriangle.lean](../SplitTriangle.lean) |
| Независимое доказательство при внешних ценах от 0.62 | [AdaptivePairs_RU.md](../AdaptivePairs_RU.md) | [AdaptivePairs.lean](../AdaptivePairs.lean) |
| Независимый локальный сертификат для цен от 1/2 на простых от M^(1/10) | [RootedTenth_RU.md](../RootedTenth_RU.md) | [RootedTenth.lean](../RootedTenth.lean) |
| Цены от 1/2 на простых от M^(1/9) | [RootedNinth_RU.md](../RootedNinth_RU.md) | [RootedNinth.lean](../RootedNinth.lean), [MixedHalfOverlap.lean](../MixedHalfOverlap.lean) |
| Смесь единичных и малых цен при ограниченной массе предшественников | [UnitAnchors_RU.md](../UnitAnchors_RU.md) | [UnitAnchors.lean](../UnitAnchors.lean) |
| Верхняя оценка 2n − n²/(5M) + o(M) для семейств, заданных насыщенными графами простых пар. Явный остаточный дефект для общих подсемейств | [WeightedGraph_RU.md](../WeightedGraph_RU.md) | [WeightedGraph.lean](../WeightedGraph.lean) |

В `Erdos708.lean` формализованы постановка и условный переход от сравнений и дополнительных гипотез к асимптотике. Письменные доказательства содержат аналитические шаги, теорему Мертенса, решето и вероятностные сравнения. Файлы Lean проверяют комбинаторную алгебру и конечные сертификаты.

Для воспроизведения достаточно Lean 4.30.0. В каталоге архива выполните `lean MassThreshold.lean`, `lean SplitTriangle.lean` и аналогично для остальных файлов. Проверка Python для результата с порогом M^(1/9) использует стандартную библиотеку.
