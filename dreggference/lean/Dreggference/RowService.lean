-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.RowService.Reserve
import Dreggference.RowService.Adversary
import Dreggference.RowService.Portfolio

/-!
# Who pays for work that strangers carry

A proof checked over many transactions needs somebody's rent for as long as it takes, and hands to finish it. The program these models were
written for is gone; what they say of a rule is not about it.

* `Reserve`: rent lent for one line of work comes back, whoever stops.
* `Handoff`: intervals of accepted work, priced once each, and the race that pays only the last hand.
* `Quotes`: which offer covers a job's costs.
* `Adversary`, `Portfolio`: what an operator that budgets every attempt can lose at most, on one job and on many (`pool_tab::risk` in the SDK).
-/
