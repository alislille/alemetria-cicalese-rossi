module

public import CheckedInterface
public import New.Corollaries.Subspace.RothRidout

@[expose] public section
/- Imports the pinned upstream theorem and supplies the final proof. -/
namespace RU8.PinnedRidout
theorem pinned_source : RU8.Interface.PinnedShape Subspace.rothThreshold Polynomial.length := by
  intro f a b r hd t α y hi hr ham hdva hdvb hden hlarge
  exact Subspace.effective_roth_ridout (f:=f) (a:=a) (b:=b) (r:=r)
    (α:=α) (y:=y) hd t hi hr ham hdva hdvb hden hlarge

theorem two_intervals_all_fixed_error_budgets : RU8.Statement :=
  RU8.Interface.game_of_pinned_shape pinned_source
#print axioms Subspace.effective_roth_ridout
#print axioms pinned_source
#print axioms two_intervals_all_fixed_error_budgets
end RU8.PinnedRidout
