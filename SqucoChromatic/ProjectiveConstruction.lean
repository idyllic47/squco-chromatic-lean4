import SqucoChromatic.DesignSpectrum

namespace SqucoChromatic.Projective
open DesignSpectrum Base
abbrev V (p : Nat) := Fin p × Fin p × Fin p
variable {p n t : Nat} [NeZero p]
def smul (a : Fin p) (v : V p) : V p := (a*v.1,a*v.2.1,a*v.2.2)
def plus (v w : V p) : V p := (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)
def sub (v w : V p) : V p := (v.1-w.1,v.2.1-w.2.1,v.2.2-w.2.2)
def zeroV : V p := (0,0,0)
omit [NeZero p] in
theorem extV {u v : V p} (x : u.1=v.1) (y : u.2.1=v.2.1) (z : u.2.2=v.2.2) : u=v :=
  Prod.ext x (Prod.ext y z)

def On (s : Fin t → V p) (v : V p) := ∃ i a, v=smul a (s i)
def Secant (s : Fin t → V p) (v : V p) := ∃ i j a b, v=plus (smul a (s i)) (smul b (s j))

private theorem on_zero (s : Fin t → V p) (i : Fin t) : On s zeroV := by
  refine ⟨i,0,?_⟩; apply extV <;> simp [zeroV,smul] <;> grind

def graph (E : FieldLabels (V p) n) (s : Fin t → V p) : SimpleGraph n where
  adj x y := x ≠ y ∧ On s (sub (E.read y) (E.read x))
  symm := by
    rintro x y ⟨ne,i,a,h⟩
    refine ⟨Ne.symm ne,i,-a,?_⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun v : V p => v.2.1) h
    have h₃ := congrArg (fun v : V p => v.2.2) h
    apply extV <;> simp only [sub,smul] at * <;> grind
  loopless _ h := h.1 rfl

private theorem step (E : FieldLabels (V p) n) (s : Fin t → V p) (i : Fin t) (x y) :
    Step (graph E s) x y ↔ On s (sub (E.read y) (E.read x)) := by
  constructor
  · rintro (rfl | h)
    · have eq : sub (E.read x) (E.read x)=zeroV := by apply extV <;> simp [sub,zeroV]
      exact eq ▸ on_zero s i
    · exact h.2
  · intro h; by_cases e : x=y
    · exact .inl e
    · exact .inr ⟨e,h⟩

theorem near_secant (E : FieldLabels (V p) n) (s : Fin t → V p) (i₀ : Fin t) (x y) :
    Near (graph E s) x y ↔ Secant s (sub (E.read y) (E.read x)) := by
  constructor
  · rintro ⟨w,hw,gw⟩
    obtain ⟨i,a,h⟩ := (step E s i₀ ..).mp hw
    obtain ⟨j,b,g⟩ := (step E s i₀ ..).mp gw
    refine ⟨i,j,a,-b,?_⟩
    have eq : sub (E.read y) (E.read x) =
        sub (sub (E.read w) (E.read x)) (sub (E.read w) (E.read y)) := by
      apply extV <;> simp only [sub] <;> grind
    rw [eq,h,g]; apply extV <;> simp only [sub,plus,smul] <;> grind
  · rintro ⟨i,j,a,b,h⟩
    let w := E.idx (plus (E.read x) (smul a (s i)))
    refine ⟨w,(step E s i₀ ..).mpr ⟨i,a,?_⟩,(step E s i₀ ..).mpr ⟨j,-b,?_⟩⟩
    · simp only [w,E.read_idx]; apply extV <;> simp only [sub,plus,smul] <;> grind
    · have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun v : V p => v.2.1) h
      have h₃ := congrArg (fun v : V p => v.2.2) h
      simp only [w,E.read_idx]; apply extV <;> simp only [sub,plus,smul] at * <;> grind

/-- A linear change of coordinates sending exactly the nonzero uncovered
directions to the selected directions witnesses square-complementarity. -/
theorem squco_of_secants (E : FieldLabels (V p) n) (s : Fin t → V p) (i₀ : Fin t)
    (f g : V p → V p) (gf : ∀ v, g (f v)=v) (fg : ∀ v, f (g v)=v)
    (linear : ∀ v w, sub (f v) (f w)=f (sub v w))
    (cover : ∀ v, Secant s v ∨ On s (f v))
    (disj : ∀ v, Secant s v → On s (f v) → v=zeroV) : IsSquco (graph E s) := by
  let perm : Permutation n := ⟨fun x => E.idx (f (E.read x)),fun x => E.idx (g (E.read x)),
    by simp [E.read_idx,E.idx_read,gf],by simp [E.read_idx,E.idx_read,fg]⟩
  apply (squco_iff_dist_ge_three _).mpr
  refine ⟨perm,fun x y => ?_⟩
  rw [near_secant E s i₀]
  change (perm.f x ≠ perm.f y ∧ On s (sub (E.read (perm.f y)) (E.read (perm.f x)))) ↔ _
  simp only [perm,E.read_idx,linear]
  constructor
  · rintro ⟨ne,on⟩ h
    have eq := disj _ h on
    have coords : E.read y=E.read x := by
      have h₁ := congrArg Prod.fst eq
      have h₂ := congrArg (fun v : V p => v.2.1) eq
      have h₃ := congrArg (fun v : V p => v.2.2) eq
      apply extV <;> simp only [sub,zeroV] at * <;> grind
    exact ne (by rw [coords])
  · intro h
    refine ⟨fun eq => h ?_,(cover _).resolve_left h⟩
    have coords : E.read x = E.read y := by
      simpa only [E.read_idx,gf] using congrArg (fun a => g (E.read a)) eq
    refine ⟨i₀,i₀,0,0,?_⟩; rw [coords]; apply extV <;> simp [sub,smul,plus] <;> grind

/-- A direction with first coordinate one contains a clique of order p. -/
theorem line_clique (E : FieldLabels (V p) n) (s : Fin t → V p)
    (i : Fin t) (unit : (s i).1=1) : HasClique (graph E s) p := by
  refine ⟨fun a => E.idx (smul a (s i)),fun a b ne => ⟨?_,i,b-a,?_⟩⟩
  · intro eq
    apply ne
    simpa only [E.read_idx,smul,unit,Fin.mul_one] using congrArg (fun x => (E.read x).1) eq
  · simp only [E.read_idx]; apply extV <;> simp only [smul,sub] <;> grind

/-- If all chosen directions are normalized in the same affine chart, the
first coordinate colors the graph with p colors. -/
theorem coordinate_coloring (E : FieldLabels (V p) n) (s : Fin t → V p)
    (unit : ∀ i, (s i).1=1) : Colorable (graph E s) p := by
  refine ⟨⟨fun x => (E.read x).1,?_⟩⟩
  rintro x y ⟨ne,i,a,h⟩ same
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun v : V p => v.2.1) h
  have h₃ := congrArg (fun v : V p => v.2.2) h
  simp only [sub,smul,unit,Fin.mul_one] at h₁
  have eq : E.read x = E.read y := by
    apply extV <;> simp only [sub,smul] at * <;> grind
  exact ne (by simpa only [E.idx_read] using congrArg E.idx eq)

theorem clique_colors {N k c} (G : SimpleGraph N) (h : HasClique G k) (color : Colorable G c) : k ≤ c := by
  obtain ⟨s,cl⟩ := h
  obtain ⟨col⟩ := color
  have nd : ((List.finRange k).map (fun i => col.color (s i))).Nodup :=
    (List.nodup_finRange k).map _ (fun i j ne => col.proper _ _ (cl i j ne))
  simpa using nd.length_le_of_subset (l₂ := List.finRange c) (fun {_} _ => List.mem_finRange _)

end SqucoChromatic.Projective
