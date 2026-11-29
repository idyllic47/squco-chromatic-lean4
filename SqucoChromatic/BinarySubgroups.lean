import SqucoChromatic.DesignSpectrum

namespace SqucoChromatic
open Base DesignSpectrum Lean.Grind

/-- In characteristic two the far set of a single multiplicative subgroup
cannot have the size required by any square-complement isomorphism. -/
theorem binary_subgroup_obstruction {F : Type} [Field F] {q d : Nat}
    (E : FieldLabels F q) (two : (2 : F) = 0) (G : SimpleGraph q)
    (s : Fin d → F) (hd : 0 < d) (nz : ∀ i, s i ≠ 0)
    (inj : ∀ i j, s i=s j → i=j) (mul : ∀ i j, ∃ k, s k=s i*s j)
    (edge : ∀ x y, G.adj x y ↔ ∃ i, E.read y = E.read x + s i) : ¬ IsSquco G := by
  classical
  let C (a : F) := a=0 ∨ ∃ i, a=s i
  let o := E.idx 0
  have label {x y : F} (e : E.idx x=E.idx y) : x=y := by
    simpa only [E.read_idx] using congrArg E.read e
  have near (r : F) : Near G o (E.idx r) ↔ ∃ a b, C a ∧ C b ∧ r=a-b := by
    have step (x : Fin q) (y : Fin q) : Step G x y ↔ C (E.read y-E.read x) := by
      unfold C Step
      rw [edge]
      constructor
      · rintro (rfl | ⟨i,h⟩)
        · left; grind
        · exact .inr ⟨i,by grind⟩
      · rintro (eq | ⟨i,h⟩)
        · left
          have e : E.read x=E.read y := by grind
          simpa only [E.idx_read] using congrArg E.idx e
        · exact .inr ⟨i,by grind⟩
    constructor
    · rintro ⟨w,hw,ht⟩
      have h := (step ..).mp hw
      have g := (step ..).mp ht
      simp only [o,E.read_idx] at h g
      exact ⟨_,_,h,g,by grind⟩
    · rintro ⟨a,b,ha,hb,eq⟩
      refine ⟨E.idx a,(step ..).mpr ?_,(step ..).mpr ?_⟩
      · simp only [o,E.read_idx]; rwa [show a-0=a by grind]
      · simp only [E.read_idx]; exact (show a-r=b by grind) ▸ hb
  have cancel (a b : F) (e : a*a=b*b) : a=b := by
    apply Classical.byContradiction
    intro no
    have nz' : a-b ≠ 0 := fun eq => no (by grind)
    have inv := Field.inv_mul_cancel nz'
    have z : (a-b)*(a-b)=0 := by
      have vanish : (2:F)*b*(a-b)=0 := by rw [two]; grind
      grind only
    have := congrArg (· * (a-b)⁻¹) z
    have one := Field.zero_ne_one (α := F)
    grind only
  -- An injective endomorphism of the finite connection set is onto it.
  have lift (f : F → F) (z : f 0=0) (fi : ∀ a b, f a=f b → a=b)
      (stable : ∀ i, ∃ j, s j=f (s i)) (a) (ha : C a) : ∃ b, C b ∧ f b=a := by
    rcases ha with rfl | ⟨i,rfl⟩
    · exact ⟨0,.inl rfl,z⟩
    let idx i := Classical.choose (stable i)
    have same i : s (idx i)=f (s i) := Classical.choose_spec (stable i)
    obtain ⟨p,hp⟩ := exists_permutation_of_injective idx (fun i j eq =>
      inj _ _ (fi _ _ ((same i).symm.trans ((congrArg s eq).trans (same j)))))
    exact ⟨s (p.inv i),.inr ⟨_,rfl⟩,by rw [← same,← hp,p.right]⟩
  intro hs
  obtain ⟨p,far⟩ := (squco_iff_dist_ge_three G).mp hs
  let i₀ : Fin d := ⟨0,hd⟩
  let y := E.idx (E.read (p.f o)+s i₀)
  have adj : G.adj (p.f o) y := (edge ..).mpr ⟨i₀,E.read_idx _⟩
  let r := E.read (p.inv y)
  have miss : ¬ Near G o (E.idx r) := (far ..).mp (by simpa only [r,E.idx_read,p.right] using adj)
  have outside : ¬ C r := fun h => miss ((near r).mpr ⟨r,0,h,.inl rfl,by grind⟩)
  have rn : r ≠ 0 := fun eq => outside (.inl eq)
  have disjoint (i) : r*r ≠ r*s i := by
    intro eq
    have inv := Field.inv_mul_cancel rn
    exact outside (.inr ⟨i,by grind only⟩)
  have squareFar : ¬ Near G o (E.idx (r*r)) := by
    intro h
    obtain ⟨a,b,ha,hb,eq⟩ := (near ..).mp h
    have get := lift (fun x => x*x) (by grind) cancel (fun i => mul i i)
    obtain ⟨u,hu,rfl⟩ := get a ha
    obtain ⟨v,hv,rfl⟩ := get b hb
    apply miss ((near r).mpr ⟨u,v,hu,hv,cancel _ _ ?_⟩)
    have vanish : (2:F)*v*(u-v)=0 := by rw [two]; grind
    grind only
  have orbitFar (i) : ¬ Near G o (E.idx (r*s i)) := by
    intro h
    obtain ⟨a,b,ha,hb,eq⟩ := (near ..).mp h
    have inv := Field.inv_mul_cancel (nz i)
    have get := lift (fun x => s i*x) (by grind) (fun a b e => by grind only) (mul i)
    obtain ⟨u,hu,rfl⟩ := get a ha
    obtain ⟨v,hv,rfl⟩ := get b hb
    exact miss ((near r).mpr ⟨u,v,hu,hv,by grind only⟩)
  let image (t : F) := p.f (E.idx t)
  have faithful {a b : F} (e : image a=image b) : a=b :=
    label (by simpa only [image,p.left] using congrArg p.inv e)
  let extra := image (r*r)
  let orbit := (List.finRange d).map (fun i => image (r*s i))
  have nd : (extra :: orbit).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      exact disjoint i (faithful eq.symm)
    · apply (List.nodup_finRange d).map
      intro i j ne eq
      have h := faithful eq
      have inv := Field.inv_mul_cancel rn
      exact ne (inj _ _ (by grind only))
  let nb := (List.finRange d).map (fun i => E.idx (E.read (p.f o)+s i))
  have inNb (a) (ha : ¬ Near G o (E.idx a)) : image a ∈ nb := by
    obtain ⟨i,eq⟩ := (edge ..).mp ((far ..).mpr ha)
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,by rw [← eq,E.idx_read]⟩
  have bound := nd.length_le_of_subset (l₂ := nb) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | horb
    · exact inNb _ squareFar
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp horb
      exact inNb _ (orbitFar i))
  simp [orbit,nb] at bound
  omega

/-- Scaling field coordinates handles arbitrary single cosets in every binary
extension field, including indices which grow with the extension degree. -/
theorem binary_coset_obstruction {F : Type} [Field F] {q d : Nat}
    (E : FieldLabels F q) (two : (2 : F) = 0) (G : SimpleGraph q)
    (s : Fin d → F) (hd : 0 < d) (nz : ∀ i, s i ≠ 0)
    (inj : ∀ i j, s i=s j → i=j) (mul : ∀ i j, ∃ k, s k=s i*s j)
    (c : F) (hc : c ≠ 0)
    (edge : ∀ x y, G.adj x y ↔ ∃ i, E.read y = E.read x + c*s i) : ¬ IsSquco G := by
  have inv := Field.inv_mul_cancel hc
  let scaled : FieldLabels F q := ⟨fun x => c⁻¹*E.read x,fun a => E.idx (c*a),
    fun a => by simp only [E.read_idx]; grind only,fun x => by
      have eq : c*(c⁻¹*E.read x)=E.read x := by grind only
      rw [eq,E.idx_read]⟩
  apply binary_subgroup_obstruction scaled two G s hd nz inj mul
  intro x y
  rw [edge]
  constructor <;> rintro ⟨i,eq⟩ <;> refine ⟨i,?_⟩ <;> dsimp [scaled] at * <;> grind only

#print axioms binary_subgroup_obstruction
#print axioms binary_coset_obstruction
end SqucoChromatic
