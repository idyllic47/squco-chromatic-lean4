import SqucoChromatic.Core

namespace SqucoChromatic
open Base

variable {n m : Nat}

private def fullPullback (H : SimpleGraph m) (f : Fin n → Fin m) : SimpleGraph n where
  adj x y := H.adj (f x) (f y)
  symm := H.symm
  loopless x := H.loopless (f x)

private theorem pullback_near (H : SimpleGraph m) (f : Fin n → Fin m)
    (onto : ∀ a, ∃ x, f x=a) (neighbor : ∀ a, ∃ b, H.adj a b) (x y) :
    Near (fullPullback H f) x y ↔ Near H (f x) (f y) := by
  constructor
  · rintro ⟨w,hw,gw⟩
    have step {a b} (h : Step (fullPullback H f) a b) : Step H (f a) (f b) :=
      h.elim (fun eq => .inl (congrArg f eq)) Or.inr
    exact ⟨_,step hw,step gw⟩
  · rintro ⟨w,hw,gw⟩
    rcases hw with eq | e <;> rcases gw with eq' | e'
    · obtain ⟨a,edge⟩ := neighbor w
      obtain ⟨z,hz⟩ := onto a
      exact ⟨z,.inr (show H.adj (f x) (f z) by rwa [eq,hz]),.inr
        (show H.adj (f y) (f z) by rwa [eq',hz])⟩
    · exact ⟨x,.inl rfl,.inr (show H.adj (f y) (f x) by rwa [eq])⟩
    · exact ⟨y,.inr (show H.adj (f x) (f y) by rwa [eq']),.inl rfl⟩
    · obtain ⟨z,hz⟩ := onto w
      exact ⟨z,.inr (show H.adj (f x) (f z) by rwa [hz]),.inr
        (show H.adj (f y) (f z) by rwa [hz])⟩

/-- A surjective homomorphism is forced to contain every edge over the target
whenever the target far permutation lifts to a permutation of the fibers. -/
theorem lifted_fiber_rigidity (G : SimpleGraph n) (H : SimpleGraph m) (hm : 2 ≤ m)
    (hg : IsSquco G) (f : Fin n → Fin m) (onto : ∀ a, ∃ x, f x=a)
    (hom : ∀ x y, G.adj x y → H.adj (f x) (f y))
    (p : Permutation m) (far : FarMap H p) (lift : Permutation n)
    (commute : ∀ x, f (lift.f x)=p.f (f x)) :
    ∀ x y, G.adj x y ↔ H.adj (f x) (f y) := by
  have hh := (squco_iff_dist_ge_three H).mpr ⟨p,far⟩
  have hs : IsSquco (fullPullback H f) := by
    apply (squco_iff_dist_ge_three _).mpr
    refine ⟨lift,fun x y => ?_⟩
    change H.adj (f (lift.f x)) (f (lift.f y)) ↔ _
    rw [commute,commute,far,pullback_near H f onto (no_isolated H hm hh)]
  exact fun x y => ⟨hom x y,Counting.squco_spanning_antichain G (fullPullback H f) hg hs hom x y⟩

/-- A common labeling of the fibers by Fin k. -/
structure UniformFibers (f : Fin n → Fin m) (k : Nat) where
  label : Fin n → Fin k
  copy : Fin m → Fin k → Fin n
  project : ∀ a j, f (copy a j)=a
  index : ∀ a j, label (copy a j)=j
  reconstruct : ∀ x, copy (f x) (label x)=x

/-- Every balanced lift of a squco base that remains squco has exactly
the same feasible color counts as the base. Partial inter-fiber joins fail. -/
theorem uniform_fiber_rigidity {k} (G : SimpleGraph n) (H : SimpleGraph m) (hm : 2 ≤ m)
    (hg : IsSquco G) (hh : IsSquco H) (f : Fin n → Fin m) (hk : 0 < k)
    (fib : UniformFibers f k) (hom : ∀ x y, G.adj x y → H.adj (f x) (f y)) :
    (∀ x y, G.adj x y ↔ H.adj (f x) (f y)) ∧ (∀ c, Colorable G c ↔ Colorable H c) := by
  obtain ⟨p,far⟩ := (squco_iff_dist_ge_three H).mp hh
  let lift : Permutation n := ⟨fun x => fib.copy (p.f (f x)) (fib.label x),
    fun x => fib.copy (p.inv (f x)) (fib.label x),
    by simp [fib.project,fib.index,p.left,fib.reconstruct],
    by simp [fib.project,fib.index,p.right,fib.reconstruct]⟩
  let j : Fin k := ⟨0,hk⟩
  have eq := lifted_fiber_rigidity G H hm hg f (fun a => ⟨_,fib.project a j⟩)
    hom p far lift (fun x => fib.project ..)
  refine ⟨eq, fun c => ⟨?_,?_⟩⟩
  · rintro ⟨col⟩
    refine ⟨⟨fun a => col.color (fib.copy a j), fun a b h => col.proper _ _ ((eq ..).mpr ?_)⟩⟩
    simpa only [fib.project] using h
  · rintro ⟨col⟩
    exact ⟨⟨fun x => col.color (f x),fun x y edge => col.proper _ _ (hom x y edge)⟩⟩

#print axioms lifted_fiber_rigidity
#print axioms uniform_fiber_rigidity
end SqucoChromatic
