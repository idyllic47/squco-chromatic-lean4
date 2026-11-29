import SqucoChromatic.Core

namespace SqucoChromatic

open Base

/-- A cover by k closed neighborhoods gives a k-coloring via the square-complement map. -/
theorem colorable_of_dominating_centers {n k : Nat} (G : SimpleGraph n)
    (hs : IsSquco G) (center : Fin k → Fin n)
    (cover : ∀ x, ∃ i, Step G x (center i)) : Colorable G k := by
  classical
  obtain ⟨p, far⟩ := (squco_iff_dist_ge_three G).mp hs
  let index x := Classical.choose (cover x)
  have step (x) : Step G x (center (index x)) := Classical.choose_spec (cover x)
  refine ⟨⟨fun x => index (p.inv x), ?_⟩⟩
  intro x y edge same
  have separated := (far (p.inv x) (p.inv y)).mp (by simpa only [p.right] using edge)
  exact separated ⟨_, step _, same ▸ step (p.inv y)⟩

/-- If all pairs are within two steps, even one edge excludes square-complementarity. -/
theorem obstruction_of_full_two_ball {n : Nat} (G : SimpleGraph n)
    (full : ∀ x y, Near G x y) {a b} (edge : G.adj a b) : ¬ IsSquco G := by
  intro hs
  obtain ⟨p, far⟩ := (squco_iff_dist_ge_three G).mp hs
  exact (far (p.inv a) (p.inv b)).mp (by simpa only [p.right] using edge) (full ..)

#print axioms colorable_of_dominating_centers
#print axioms obstruction_of_full_two_ball

end SqucoChromatic
