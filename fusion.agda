-- Fusion analysis plan:
-- 1. Keep Solution as the raw ILP assignment (currently cluster labels).
-- 2. Make analyze state/check the paper's ILP constraints for that assignment.
-- 3. Derive a proof-carrying BuildSolution from a valid assignment; it contains
--    schedules, environments, and routing evidence needed by the builder.
-- 4. Have optimize build from that derived plan, then prove soundness from the
--    checked constraints. Extend the raw assignment as more operations and
--    their ILP variables are added.
--
-- ILP paper sources (relative to this file):
--   ilp paper/ilp/ilp.tex                    graph and fusion constraints
--   ilp paper/ilp/backpermute.tex            traversal-order constraints
--   ilp paper/clustering/inference-rules.tex  legal cluster merges
--   ilp paper/clustering/problem.tex          clustering requirements

open import Fusion.Example
open import Fusion.Sound
