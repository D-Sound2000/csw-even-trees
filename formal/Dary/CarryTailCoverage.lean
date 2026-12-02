import Dary.CarryTail
import Dary.RootCoverage

namespace Dary.Root.Coverage

/-- Discharge the complete large-minimum branch of the root partition split. -/
theorem tail_verified : Tail := by
  intro d k s x hd hi ter hp _ pk prior mid reg size
  obtain ⟨len,gap,range,_,near⟩ := reg
  cases x with
  | zero => omega
  | succ y =>
    right
    rw [Nat.add_one_sub_one]
    by_cases eq : d=3
    · subst eq
      by_cases high : 24≤k/3
      · have ss : 12*(k/3)≤s := by simpa only [tailStart,if_pos rfl,if_pos high] using size
        exact Carry.Tail.three_scaled prior mid len range (by omega) high pk ss near
      · have ss : 64*(k/3)≤s := by simpa only [tailStart,if_pos rfl,if_neg high] using size
        exact Carry.Tail.three_small prior mid len range (by omega) (ter rfl) (by omega) pk ss near
    · have ss : 24*(k/d)≤s := by simpa only [tailStart,if_neg eq] using size
      exact Carry.Tail.four_to_eleven (by omega) hi prior mid len range (by omega) hp pk ss near

end Dary.Root.Coverage
