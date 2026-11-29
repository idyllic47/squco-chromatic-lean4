import Std

namespace SqucoChromatic.Base

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

variable {n : Nat} (G : SimpleGraph n)

def Step (x y : Fin n) := x = y ∨ G.adj x y
def Near (x y : Fin n) := ∃ w, Step G x w ∧ Step G y w

private theorem stay (x : Fin n) : Step G x x := Or.inl rfl
private theorem step_sym {x y} : Step G x y → Step G y x
  | .inl e => .inl e.symm
  | .inr e => .inr (G.symm e)
private theorem near_step {x y} (h : Step G x y) : Near G x y :=
  ⟨y, h, stay G y⟩
private theorem near_sym {x y} : Near G x y → Near G y x :=
  fun ⟨w,h,k⟩ => ⟨w,k,h⟩

def GraphSquare : SimpleGraph n where
  adj x y := x ≠ y ∧ Near G x y
  symm h := ⟨Ne.symm h.1, near_sym G h.2⟩
  loopless _ h := h.1 rfl

def GraphComplement : SimpleGraph n where
  adj x y := x ≠ y ∧ ¬ G.adj x y
  symm h := ⟨Ne.symm h.1, fun e => h.2 (G.symm e)⟩
  loopless _ h := h.1 rfl

structure Permutation (n : Nat) where
  f : Fin n → Fin n
  inv : Fin n → Fin n
  left : ∀ x, inv (f x) = x
  right : ∀ x, f (inv x) = x

private theorem Permutation.inj (p : Permutation n) {x y} (e : p.f x = p.f y) : x = y := by
  simpa only [p.left] using congrArg p.inv e

def IsIso (H : SimpleGraph n) (p : Permutation n) :=
  ∀ x y, G.adj x y ↔ H.adj (p.f x) (p.f y)

def IsSquco := ∃ p, IsIso (GraphSquare G) (GraphComplement G) p
def FarMap (p : Permutation n) := ∀ x y, G.adj (p.f x) (p.f y) ↔ ¬ Near G x y

theorem squco_iff_dist_ge_three : IsSquco G ↔ ∃ p, FarMap G p := by
  classical
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p, fun x y => ?_⟩
    specialize h x y
    change (x ≠ y ∧ Near G x y) ↔ (p.f x ≠ p.f y ∧ ¬ G.adj _ _) at h
    by_cases e : x = y
    · subst y
      simp [G.loopless, near_step G (stay G x)]
    · have ne : p.f x ≠ p.f y := fun eq => e (p.inj eq)
      exact ⟨fun a b => (h.mp ⟨e,b⟩).2 a,
        fun b => Classical.byContradiction (fun a => b (h.mpr ⟨ne,a⟩).2)⟩
  · rintro ⟨p,h⟩
    refine ⟨p, fun x y => ?_⟩
    change (x ≠ y ∧ Near G x y) ↔ (p.f x ≠ p.f y ∧ ¬ G.adj _ _)
    rw [h]
    simp only [Classical.not_not]
    exact and_congr ⟨fun ne eq => ne (p.inj eq), fun ne eq => ne (congrArg p.f eq)⟩ Iff.rfl

def HasInducedPath (k : Nat) := ∃ v : Fin k → Fin n,
  (∀ i j, v i = v j → i = j) ∧
  ∀ i j, G.adj (v i) (v j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

private def cyclic (x y : Fin 7) := (x.val+1)%7 = y.val ∨ (y.val+1)%7 = x.val

def C7 : SimpleGraph 7 where
  adj := cyclic
  symm h := h.elim Or.inr Or.inl
  loopless := by unfold cyclic; decide +kernel

theorem c7_is_squco : IsSquco C7 := by
  apply (squco_iff_dist_ge_three C7).mpr
  let p : Permutation 7 := ⟨fun x => ⟨(5*x.val)%7, by omega⟩,
    fun x => ⟨(3*x.val)%7, by omega⟩, by decide +kernel, by decide +kernel⟩
  refine ⟨p, ?_⟩
  unfold FarMap Near Step C7 cyclic
  dsimp [p]
  decide +kernel

theorem c7_has_P6 : HasInducedPath C7 6 := by
  refine ⟨fun i => ⟨i.val, by omega⟩, ?_, ?_⟩
  · decide +kernel
  · unfold C7 cyclic
    decide +kernel

private theorem other (hn : 2 ≤ n) (x : Fin n) : ∃ y, y ≠ x := by
  by_cases h : x.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp_all⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e.symm)⟩

theorem no_isolated (hn : 2 ≤ n) (hs : IsSquco G) (x : Fin n) : ∃ y, G.adj x y := by
  classical
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  apply Classical.byContradiction
  intro iso
  have universal (z : Fin n) : Step G (p.f x) z := by
    rw [← p.right z]
    by_cases e : x = p.inv z
    · exact Or.inl (congrArg p.f e)
    · apply Or.inr
      apply (h ..).mpr
      rintro ⟨w,hx,hz⟩
      rcases hx with rfl | a
      · exact hz.elim (fun eq => e eq.symm) (fun a => iso ⟨_, G.symm a⟩)
      · exact iso ⟨_,a⟩
  obtain ⟨y,hy⟩ := other hn (p.f x)
  have edge := (universal y).resolve_left (Ne.symm hy)
  have far := (h (p.inv (p.f x)) (p.inv y)).mp (by simpa only [p.right] using edge)
  exact far ⟨_, step_sym G (universal _), step_sym G (universal _)⟩

theorem rad_ge_three (hn : 2 ≤ n) (hs : IsSquco G) (x : Fin n) : ∃ y, ¬ Near G x y := by
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  obtain ⟨y,a⟩ := no_isolated G hn hs (p.f x)
  exact ⟨p.inv y, (h ..).mp (by simpa only [p.right] using a)⟩

theorem no_dominating_clique (hn : 2 ≤ n) (hs : IsSquco G) (K : Fin n → Prop)
    (mem : ∃ x, K x) (cl : ∀ x y, K x → K y → Step G x y) :
    ¬ ∀ z, ∃ y, K y ∧ Step G z y := by
  intro dom
  obtain ⟨x,hx⟩ := mem
  obtain ⟨z,hz⟩ := rad_ge_three G hn hs x
  obtain ⟨y,hy,a⟩ := dom z
  exact hz ⟨y, cl x y hx hy, a⟩

theorem no_dominating_edge (hn : 2 ≤ n) (hs : IsSquco G) {x y} (a : G.adj x y) :
    ¬ ∀ z, Step G z x ∨ Step G z y := by
  intro dom
  obtain ⟨z,hz⟩ := rad_ge_three G hn hs x
  exact (dom z).elim (fun b => hz ⟨x,stay G x,b⟩) (fun b => hz ⟨y,Or.inr a,b⟩)

theorem diam_in_three_four (hn : 2 ≤ n) (hs : IsSquco G) :
    (∀ x, ∃ y, ¬ Near G x y) ∧ ∀ x y, ∃ w, Near G x w ∧ Near G y w := by
  classical
  refine ⟨rad_ge_three G hn hs, fun x y => ?_⟩
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  apply Classical.byContradiction
  intro disj
  have far : ¬ Near G x y := fun b => disj ⟨y,b,near_step G (stay G y)⟩
  apply no_dominating_edge G hn hs ((h ..).mpr far)
  intro z
  rw [← p.right z]
  by_cases b : Near G x (p.inv z)
  · exact Or.inr (Or.inr (G.symm ((h ..).mpr (fun c => disj ⟨_,b,c⟩))))
  · exact Or.inl (Or.inr (G.symm ((h ..).mpr b)))

inductive Reach : Fin n → Fin n → Prop where
  | refl (x) : Reach x x
  | extend : Reach x y → G.adj y z → Reach x z

theorem connected (hn : 2 ≤ n) (hs : IsSquco G) (x y : Fin n) : Reach G x y := by
  have extendStep {a b c} (r : Reach G a b) (s : Step G b c) : Reach G a c := by
    rcases s with rfl | h
    · exact r
    · exact .extend r h
  obtain ⟨w,⟨u,xu,wu⟩,⟨v,yv,wv⟩⟩ := (diam_in_three_four G hn hs).2 x y
  exact extendStep (extendStep (extendStep (extendStep (.refl x) xu) (step_sym G wu)) wv)
    (step_sym G yv)

#print axioms squco_iff_dist_ge_three
#print axioms c7_is_squco
#print axioms c7_has_P6
#print axioms no_isolated
#print axioms rad_ge_three
#print axioms diam_in_three_four
#print axioms connected
#print axioms no_dominating_clique
#print axioms no_dominating_edge


/-- A nonempty open neighbourhood inclusion also includes the closed two-balls. -/
private theorem near_mono (hn : 2 ≤ n) (hs : IsSquco G) {x y : Fin n}
    (inc : ∀ z, G.adj x z → G.adj y z) : ∀ z, Near G x z → Near G y z := by
  rintro z ⟨w,hx,hz⟩
  rcases hx with rfl | a
  · rcases hz with rfl | b
    · obtain ⟨u,a⟩ := no_isolated G hn hs _
      exact ⟨u,Or.inr (inc u a),Or.inr a⟩
    · exact near_step G (Or.inr (inc z (G.symm b)))
  · exact ⟨w,Or.inr (inc w a),hz⟩

private theorem repetition {α : Type} [DecidableEq α] (l : List α) (t : Nat → α)
    (cover : ∀ i, t i ∈ l) : ∃ i j, i < j ∧ t i = t j := by
  classical
  by_cases h : ∃ k, t 0 = t (k+1)
  · obtain ⟨k,h⟩ := h
    exact ⟨0,k+1,by omega,h⟩
  · let rest := l.erase (t 0)
    have shorter : rest.length < l.length := by
      have := List.length_pos_of_mem (cover 0)
      simp only [rest, List.length_erase_of_mem (cover 0)]
      omega
    have cov (k) : t (k+1) ∈ rest := by
      apply (List.mem_erase_of_ne (fun e => h ⟨k,e.symm⟩)).mpr
      exact cover _
    obtain ⟨i,j,lt,eq⟩ := repetition rest (fun k => t (k+1)) cov
    exact ⟨i+1,j+1,by omega,eq⟩
termination_by l.length

/-- Comparable closed two-balls have nonadjacent centers. -/
theorem nonedge_of_nested_balls (hn : 2 ≤ n) (hs : IsSquco G) {x y : Fin n}
    (inc : ∀ z, Near G x z → Near G y z) : ¬ G.adj x y := by
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  let f (q : Fin n × Fin n) := (p.f q.2, p.f q.1)
  let t : Nat → Fin n × Fin n := Nat.rec (x,y) (fun _ q => f q)
  have succ (i) : t (i+1) = f (t i) := rfl
  have inj {q r} (e : f q = f r) : q = r :=
    Prod.ext (p.inj (congrArg Prod.snd e)) (p.inj (congrArg Prod.fst e))
  have nested (i) : ∀ z, Near G (t i).1 z → Near G (t i).2 z := by
    induction i with
    | zero => exact inc
    | succ i ih =>
      apply near_mono G hn hs
      intro z
      rw [← p.right z]
      exact fun e => (h ..).mpr (fun b => (h ..).mp e (ih _ b))
  have stepNonedge (k) : ¬ G.adj (t (k+1)).1 (t (k+1)).2 := by
    apply fun e => (h ..).mp e ?_
    exact nested k _ (near_step G (stay G _))
  let vertices := List.finRange n
  obtain ⟨i,j,lt,eq⟩ := repetition (vertices.flatMap (fun a => vertices.map (Prod.mk a))) t
    (fun i => List.mem_flatMap.mpr ⟨(t i).1,List.mem_finRange _,List.mem_map.mpr
      ⟨(t i).2,List.mem_finRange _,rfl⟩⟩)
  obtain ⟨k,hk⟩ : ∃ k, j = i+(k+1) := ⟨j-i-1,by omega⟩
  subst j
  have cancel (a b) : t a = t (a+b) → t 0 = t b := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add, succ, succ (a+b)]
      exact fun e => ih (inj e)
  have bad := stepNonedge k
  rw [← cancel i (k+1) eq] at bad
  exact bad

theorem min_deg_ge_two (hn : 2 ≤ n) (hs : IsSquco G) (x : Fin n) :
    ∃ y z, G.adj x y ∧ G.adj x z ∧ y ≠ z := by
  classical
  obtain ⟨y,a⟩ := no_isolated G hn hs x
  apply Classical.byContradiction
  intro bad
  apply nonedge_of_nested_balls G hn hs (x := x) (y := y) _ a
  rintro z ⟨w,b,c⟩
  rcases b with rfl | b
  · exact ⟨x,Or.inr (G.symm a),c⟩
  · have eq : y = w := Classical.byContradiction (fun ne => bad ⟨y,w,a,b,ne⟩)
    exact ⟨w,Or.inl eq,c⟩

#print axioms nonedge_of_nested_balls
#print axioms min_deg_ge_two


/-- Construction tree for the canonical decomposition of a bipartite matrix.
The two Booleans give the upper-right and lower-left constant blocks. -/
inductive MatrixTree where
  | row
  | col
  | join (upper lower : Bool) (left right : MatrixTree)

namespace MatrixTree

def Rows : MatrixTree → Type
  | row => Unit
  | col => Empty
  | join _ _ l r => Sum l.Rows r.Rows

def Cols : MatrixTree → Type
  | row => Empty
  | col => Unit
  | join _ _ l r => Sum l.Cols r.Cols

def entry : (t : MatrixTree) → t.Rows → t.Cols → Bool
  | row, _, c => nomatch c
  | col, a, _ => nomatch a
  | join _ _ l _, .inl a, .inl c => l.entry a c
  | join u _ _ _, .inl _, .inr _ => u
  | join _ d _ _, .inr _, .inl _ => d
  | join _ _ _ r, .inr a, .inr c => r.entry a c

def CommonOne (t : MatrixTree) :=
  ∀ a b : t.Rows, ∃ c : t.Cols, t.entry a c = true ∧ t.entry b c = true

def CommonZero (t : MatrixTree) :=
  ∀ c d : t.Cols, ∃ a : t.Rows, t.entry a c = false ∧ t.entry a d = false

/-- The two same-part distance conditions of a bipartite squco graph
are incompatible with total canonical decomposability. -/
theorem canonical_obstruction (t : MatrixTree) : ¬ (t.CommonOne ∧ t.CommonZero) := by
  induction t with
  | row =>
    rintro ⟨h,_⟩
    obtain ⟨e,_⟩ := h () ()
    exact nomatch e
  | col =>
    rintro ⟨_,h⟩
    obtain ⟨e,_⟩ := h () ()
    exact nomatch e
  | join u d l r il ir =>
    rintro ⟨o,z⟩
    have oneL (noR : u = false ∨ (r.Cols → False)) :
        l.CommonOne := by
      intro a b
      obtain ⟨w,ha,hb⟩ := o (.inl a) (.inl b)
      cases w with
      | inl w => exact ⟨w,ha,hb⟩
      | inr w =>
        change u = true at ha
        rcases noR with no | no
        · simp_all
        · exact (no w).elim
    have oneR (noL : d = false ∨ (l.Cols → False)) : r.CommonOne := by
      intro a b
      obtain ⟨w,ha,hb⟩ := o (.inr a) (.inr b)
      cases w with
      | inr w => exact ⟨w,ha,hb⟩
      | inl w =>
        change d = true at ha
        rcases noL with no | no
        · simp_all
        · exact (no w).elim
    have zeroL (noR : d = true ∨ (r.Rows → False)) : l.CommonZero := by
      intro a b
      obtain ⟨w,ha,hb⟩ := z (.inl a) (.inl b)
      cases w with
      | inl w => exact ⟨w,ha,hb⟩
      | inr w =>
        change d = false at ha
        rcases noR with no | no
        · simp_all
        · exact (no w).elim
    have zeroR (noL : u = true ∨ (l.Rows → False)) : r.CommonZero := by
      intro a b
      obtain ⟨w,ha,hb⟩ := z (.inr a) (.inr b)
      cases w with
      | inr w => exact ⟨w,ha,hb⟩
      | inl w =>
        change u = false at ha
        rcases noL with no | no
        · simp_all
        · exact (no w).elim
    cases u <;> cases d
    · by_cases left : Nonempty l.Rows
      · have empty : (r.Rows → False) := fun b => by
          obtain ⟨a⟩ := left
          obtain ⟨w,ha,hb⟩ := o (.inl a) (.inr b)
          cases w <;> contradiction
        exact il ⟨oneL (Or.inl rfl),zeroL (Or.inr empty)⟩
      · exact ir ⟨oneR (Or.inl rfl),zeroR (Or.inr (fun a => left ⟨a⟩))⟩
    · exact il ⟨oneL (Or.inl rfl),zeroL (Or.inl rfl)⟩
    · exact ir ⟨oneR (Or.inl rfl),zeroR (Or.inl rfl)⟩
    · by_cases left : Nonempty l.Cols
      · have empty : (r.Cols → False) := fun b => by
          obtain ⟨a⟩ := left
          obtain ⟨w,ha,hb⟩ := z (.inl a) (.inr b)
          cases w <;> contradiction
        exact il ⟨oneL (Or.inr empty),zeroL (Or.inl rfl)⟩
      · exact ir ⟨oneR (Or.inr (fun c => left ⟨c⟩)),zeroR (Or.inl rfl)⟩

end MatrixTree

#print axioms MatrixTree.canonical_obstruction


private theorem end_extension (hn : 2 ≤ n) (hs : IsSquco G) {x y} (e : G.adj x y) :
    ∃ a u, G.adj a u ∧ G.adj u x ∧ ¬ Near G a y := by
  classical
  have ex : ∃ a, Near G x a ∧ ¬ Near G y a := by
    apply Classical.byContradiction
    intro bad
    apply nonedge_of_nested_balls G hn hs _ e
    exact fun z h => Classical.byContradiction (fun k => bad ⟨z,h,k⟩)
  obtain ⟨a,⟨u,hx,ha⟩,far⟩ := ex
  have no : ¬ Step G a x := fun b => far ⟨x, Or.inr (G.symm e), b⟩
  rcases hx with rfl | hx
  · exact (no ha).elim
  rcases ha with rfl | ha
  · exact (no (Or.inr (G.symm hx))).elim
  exact ⟨a,u,ha,G.symm hx,fun b => far (near_sym G b)⟩

private def six {α : Type} (a u x y v b : α) : Fin 6 → α
  | 0 => a
  | 1 => u
  | 2 => x
  | 3 => y
  | 4 => v
  | 5 => b

def Consecutive {k} (i j : Fin k) := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- An ordered six-vertex witness around any specified oriented edge.
Only the outer pair (0,5) and the inner pair (1,4) may be chords. -/
theorem edge_six_frame (hn : 2 ≤ n) (hs : IsSquco G) {x y} (e : G.adj x y) :
    ∃ s : Fin 6 → Fin n, s 2 = x ∧ s 3 = y ∧
      (∀ i j, s i = s j → i = j) ∧
      ∀ i j, i < j → (G.adj (s i) (s j) ↔ Consecutive i j ∨
        (i = 0 ∧ j = 5 ∧ G.adj (s 0) (s 5)) ∨
        (i = 1 ∧ j = 4 ∧ G.adj (s 1) (s 4))) := by
  obtain ⟨a,u,au,ux,ay⟩ := end_extension G hn hs e
  obtain ⟨b,v,bv,vy,bx⟩ := end_extension G hn hs (G.symm e)
  have av : ¬ Step G a v := fun h => ay ⟨v,h,Or.inr (G.symm vy)⟩
  have ax : ¬ Step G a x := fun h => ay ⟨x,h,Or.inr (G.symm e)⟩
  have uy : ¬ Step G u y := fun h => ay ⟨u,Or.inr au,step_sym G h⟩
  have bu : ¬ Step G b u := fun h => bx ⟨u,h,Or.inr (G.symm ux)⟩
  have by' : ¬ Step G b y := fun h => bx ⟨y,h,Or.inr e⟩
  have vx : ¬ Step G v x := fun h => bx ⟨v,Or.inr bv,step_sym G h⟩
  have ay' : ¬ Step G a y := fun h => ay (near_step G h)
  have bx' : ¬ Step G b x := fun h => bx (near_step G h)
  refine ⟨six a u x y v b,rfl,rfl,?_,?_⟩
  all_goals
    simp only [Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, six, Consecutive,
      Fin.isValue] <;> try trivial
    simp_all +decide [Step] <;> repeat' apply And.intro
  all_goals grind [G.symm, G.loopless]

#print axioms edge_six_frame


def RingEdge (i j : Fin 6) := (i.val+1)%6 = j.val ∨ (j.val+1)%6 = i.val

structure DominatingHexagon where
  c : Fin 6 → Fin n
  inj : ∀ i j, c i = c j → i = j
  ring : ∀ i j, G.adj (c i) (c j) ↔ RingEdge i j
  dom : ∀ z, ∃ i, Step G z (c i)

private def rot6 (i j : Fin 6) : Fin 6 := ⟨(i.val+j.val)%6, by omega⟩

private theorem two_contacts (C : DominatingHexagon G) (free : ¬ HasInducedPath G 6)
    (z : Fin n) : ∃ i j, i ≠ j ∧ Step G z (C.c i) ∧ Step G z (C.c j) := by
  obtain ⟨i,hi⟩ := C.dom z
  apply Classical.byContradiction
  intro bad
  have unique {j} (h : Step G z (C.c j)) : j = i :=
    Classical.byContradiction (fun ne => bad ⟨j,i,ne,h,hi⟩)
  have ext (k) : z ≠ C.c k := by
    intro eq
    have hk := unique (Or.inl eq)
    subst k
    have r : RingEdge i (rot6 i 1) := by
      exact (show ∀ t, RingEdge t (rot6 t 1) by unfold RingEdge rot6; decide +kernel) i
    have hn := unique (Or.inr (eq ▸ (C.ring ..).mpr r))
    exact (show ∀ t, rot6 t 1 ≠ t by unfold rot6; decide +kernel) i hn
  have adjiff (k) : G.adj z (C.c k) ↔ k = i :=
    ⟨fun a => unique (Or.inr a),fun eq => eq ▸ hi.resolve_left (ext _)⟩
  let s := six z (C.c i) (C.c (rot6 i 1)) (C.c (rot6 i 2))
    (C.c (rot6 i 3)) (C.c (rot6 i 4))
  have ce (k l) : C.c k = C.c l ↔ k = l := ⟨C.inj k l,congrArg C.c⟩
  have rev (k) : G.adj (C.c k) z ↔ k = i := ⟨fun h => (adjiff k).mp (G.symm h),
    fun h => G.symm ((adjiff k).mpr h)⟩
  apply free
  refine ⟨s,?_,?_⟩
  all_goals
    simp [s,Fin.forall_fin_succ,six, ce, ext, eq_comm (b := z), C.ring,
      adjiff,rev,G.loopless]
    repeat' apply And.intro
  all_goals
    generalize i = j
    revert j
    simp only [rot6, RingEdge]
    decide +kernel

/-- In the dominating induced six-cycle branch, avoiding P6 forces a triangle. -/
theorem hexagon_P6_or_triangle (hs : IsSquco G) (C : DominatingHexagon G) :
    HasInducedPath G 6 ∨ ∃ x y z, G.adj x y ∧ G.adj y z ∧ G.adj z x := by
  classical
  apply Classical.or_iff_not_imp_left.mpr
  intro free
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  let q (i : Fin 6) := p.f (p.f (C.c i))
  have pair (i j : Fin 6)
      (mid : ∃ k, RingEdge i k ∧ RingEdge j k)
      (cover : ∀ k l : Fin 6, k ≠ l →
        (k = i ∨ RingEdge i k) ∨ (k = j ∨ RingEdge j k) ∨
        (l = i ∨ RingEdge i l) ∨ (l = j ∨ RingEdge j l)) : G.adj (q i) (q j) := by
    apply (h ..).mpr
    rintro ⟨w,wi,wj⟩
    obtain ⟨m,im,jm⟩ := mid
    have nij : Near G (C.c i) (C.c j) :=
      ⟨_,Or.inr ((C.ring ..).mpr im),Or.inr ((C.ring ..).mpr jm)⟩
    rcases wi with ew | ai
    · subst w
      rcases wj with ew | aj
      · have eq := C.inj _ _ (p.inj ew)
        subst j
        -- The cover for equal centers cannot cover all but one cycle position.
        have two : ∀ t : Fin 6, ∃ k l : Fin 6, k ≠ l ∧
            ¬(k=t ∨ RingEdge t k) ∧ ¬(l=t ∨ RingEdge t l) := by
          unfold RingEdge
          decide +kernel
        obtain ⟨k,l,ne,hk,hl⟩ := two i
        grind
      · exact (h ..).mp (G.symm aj) nij
    · rcases wj with ew | aj
      · subst w
        exact (h ..).mp ai nij
      · let z := p.inv w
        have noti : ¬ Near G (C.c i) z := (h ..).mp (by simpa [z,p.right] using ai)
        have notj : ¬ Near G (C.c j) z := (h ..).mp (by simpa [z,p.right] using aj)
        obtain ⟨k,l,ne,hk,hl⟩ := two_contacts G C free z
        have hit {a b} (s : Step G z (C.c b)) (d : b = a ∨ RingEdge a b) :
            Near G (C.c a) z :=
          ⟨C.c b, d.elim (fun eq => Or.inl (congrArg C.c eq.symm))
            (fun e => Or.inr ((C.ring ..).mpr e)), s⟩
        exact (cover k l ne).elim (fun e => noti (hit hk e)) (fun e => e.elim
          (fun t => notj (hit hk t)) (fun t => t.elim
            (fun v => noti (hit hl v)) (fun v => notj (hit hl v))))
  refine ⟨q 0,q 2,q 4,pair 0 2 ?_ ?_,pair 2 4 ?_ ?_,pair 4 0 ?_ ?_⟩
  all_goals unfold RingEdge; decide +kernel

#print axioms hexagon_P6_or_triangle


/-- A star with center x cannot dominate, even if its leaves have extra edges. -/
theorem no_dominating_star (hn : 2 ≤ n) (hs : IsSquco G) (x : Fin n) :
    ¬ ∀ z, ∃ leaf, Step G x leaf ∧ Step G z leaf := by
  obtain ⟨z,h⟩ := rad_ge_three G hn hs x
  exact fun dom => h (dom z)

/-- Domination by a biclique forces every cross-pair to be far after one
application of the squco permutation, hence adjacent again after two. -/
theorem biclique_cross_image {p : Permutation n} (h : FarMap G p)
    (A B : Fin n → Prop) (cross : ∀ a b, A a → B b → G.adj a b)
    (dom : ∀ z, ∃ t, (A t ∨ B t) ∧ Step G z t)
    {a b} (ha : A a) (hb : B b) :
    ¬ Near G (p.f a) (p.f b) ∧ G.adj (p.f (p.f a)) (p.f (p.f b)) := by
  have ab := cross a b ha hb
  have ne : a ≠ b := fun eq => G.loopless b (eq ▸ ab)
  have near := near_step G (Or.inr ab)
  have far : ¬ Near G (p.f a) (p.f b) := by
    rintro ⟨w,aw,bw⟩
    rcases aw with eq | aw
    · subst w
      exact bw.elim (fun e => ne (p.inj e).symm) (fun e => (h ..).mp (G.symm e) near)
    · rcases bw with eq | bw
      · subst w
        exact (h ..).mp aw near
      · obtain ⟨t,side,wt⟩ := dom (p.inv w)
        rcases side with at' | bt
        · apply (h b (p.inv w)).mp (by simpa only [p.right] using bw)
          exact ⟨t,Or.inr (G.symm (cross t b at' hb)),wt⟩
        · apply (h a (p.inv w)).mp (by simpa only [p.right] using aw)
          exact ⟨t,Or.inr (cross a t ha bt),wt⟩
  exact ⟨far,(h ..).mpr far⟩

#print axioms no_dominating_star
#print axioms biclique_cross_image


/-- Some closed three-ball covers the graph. Together with rad_ge_three
this gives exact radius three. -/
theorem rad_eq_three (hn : 2 ≤ n) (hs : IsSquco G) :
    (∀ x, ∃ y, ¬ Near G x y) ∧ ∃ w, ∀ z, ∃ v, Step G w v ∧ Near G v z := by
  classical
  refine ⟨rad_ge_three G hn hs, ?_⟩
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨b,hb⟩ := rad_ge_three G hn hs (p.f x)
  let y := p.inv b
  have far : ¬ Near G (p.f x) (p.f y) := by simpa [y,p.right] using hb
  have close : Near G x y := Classical.byContradiction (fun k =>
    far (near_step G (Or.inr ((h ..).mpr k))))
  obtain ⟨w,xw,yw⟩ := close
  refine ⟨w,fun z => ?_⟩
  by_cases xz : Near G x z
  · exact ⟨x,step_sym G xw,xz⟩
  · refine ⟨y,step_sym G yw,Classical.byContradiction (fun yz => far ?_)⟩
    exact ⟨p.f z,Or.inr ((h ..).mpr xz),Or.inr ((h ..).mpr yz)⟩

#print axioms rad_eq_three


theorem two_far (hn : 2 ≤ n) (hs : IsSquco G) (x : Fin n) :
    ∃ a b, a ≠ b ∧ ¬ Near G x a ∧ ¬ Near G x b := by
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  obtain ⟨y,z,ay,az,ne⟩ := min_deg_ge_two G hn hs (p.f x)
  exact ⟨p.inv y,p.inv z,fun eq => ne (by simpa only [p.right] using congrArg p.f eq),
    (h ..).mp (by simpa only [p.right] using ay),(h ..).mp (by simpa only [p.right] using az)⟩

private def pattern (outer inner : Bool) (i j : Fin 6) :=
  Consecutive i j ∨ ((i = 0 ∧ j = 5 ∨ i = 5 ∧ j = 0) ∧ outer = true) ∨
  ((i = 1 ∧ j = 4 ∨ i = 4 ∧ j = 1) ∧ inner = true)

private theorem cover_seven (bound : n ≤ 7) {s : Fin 6 → Fin n}
    (inj : ∀ i j, s i = s j → i = j) (a b : Fin n) (ne : a ≠ b) :
    (∃ i, s i = a) ∨ ∃ i, s i = b := by
  classical
  apply Classical.byContradiction
  intro no
  let l := (List.finRange 6).map s
  have nd : l.Nodup := (List.nodup_finRange 6).map s (fun i j h eq => h (inj i j eq))
  have ha : a ∉ l := fun h => no (Or.inl (by obtain ⟨i,_,e⟩ := List.mem_map.mp h; exact ⟨i,e⟩))
  have hb : b ∉ l := fun h => no (Or.inr (by obtain ⟨i,_,e⟩ := List.mem_map.mp h; exact ⟨i,e⟩))
  have big : (a::b::l).Nodup := by simp [ne,ha,hb,nd]
  have le := big.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
  simp [l] at le
  omega

theorem squco_has_P6_le_seven (hn : 2 ≤ n) (bound : n ≤ 7) (hs : IsSquco G) :
    HasInducedPath G 6 := by
  letI : DecidableRel G.adj := fun _ _ => Classical.propDecidable _
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨y,xy⟩ := no_isolated G hn hs x
  obtain ⟨s,_,_,inj,upper⟩ := edge_six_frame G hn hs xy
  let outer := decide (G.adj (s 0) (s 5))
  let inner := decide (G.adj (s 1) (s 4))
  have sym (i j) : pattern outer inner i j ↔ pattern outer inner j i := by
    unfold pattern Consecutive
    grind
  have adj (i j) : G.adj (s i) (s j) ↔ pattern outer inner i j := by
    have up {a b} (lt : a < b) : G.adj (s a) (s b) ↔ pattern outer inner a b := by
      rw [upper a b lt]
      simp only [pattern,outer,inner,decide_eq_true_eq]
      grind
    rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
    · exact up lt
    · have eq' := Fin.ext eq
      subst j
      simp [G.loopless,pattern,Consecutive]
      omega
    · rw [sym]
      exact ⟨fun e => (up gt).mp (G.symm e),fun p => G.symm ((up gt).mpr p)⟩
  have close {i j : Fin 6} (h : ∃ k, (i = k ∨ pattern outer inner i k) ∧
      (j = k ∨ pattern outer inner j k)) : Near G (s i) (s j) := by
    obtain ⟨k,ik,jk⟩ := h
    have step {a} (d : a = k ∨ pattern outer inner a k) : Step G (s a) (s k) :=
      d.elim (fun e => Or.inl (congrArg s e)) (fun e => Or.inr ((adj ..).mpr e))
    exact ⟨s k,step ik,step jk⟩
  by_cases hi : inner = true
  · have allNear (j) : Near G (s 1) (s j) := by
      apply close
      rw [hi]
      exact (show ∀ (o : Bool) (t : Fin 6), ∃ k, (1 = k ∨ pattern o true 1 k) ∧
        (t = k ∨ pattern o true t k) by intro o; cases o <;> unfold pattern Consecutive <;> decide +kernel) outer j
    obtain ⟨a,b,ne,fa,fb⟩ := two_far G hn hs (s 1)
    rcases cover_seven bound inj a b ne with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (fa (allNear i)).elim
    · exact (fb (allNear i)).elim
  by_cases ho : outer = true
  · have ringNear (i j : Fin 6) (ne : j ≠ rot6 i 3) : Near G (s i) (s j) := by
      apply close
      rw [ho]
      exact (show ∀ (d : Bool) (i j : Fin 6), j ≠ rot6 i 3 → ∃ k,
        (i = k ∨ pattern true d i k) ∧ (j = k ∨ pattern true d j k) by
          intro d; cases d <;> unfold pattern Consecutive rot6 <;> decide +kernel) inner i j ne
    have outside (i : Fin 6) : ∃ t, (∀ k, s k ≠ t) ∧ ¬ Near G (s i) t := by
      obtain ⟨a,b,ne,fa,fb⟩ := two_far G hn hs (s i)
      by_cases ha : ∃ k, s k = a
      · obtain ⟨j,rfl⟩ := ha
        have hj : j = rot6 i 3 := Classical.byContradiction (fun h => fa (ringNear i j h))
        refine ⟨b,fun k eq => ?_,fb⟩
        subst b
        have hk : k ≠ rot6 i 3 := fun e => ne (congrArg s (hj.trans e.symm))
        exact fb (ringNear i k hk)
      · exact ⟨a,fun k e => ha ⟨k,e⟩,fa⟩
    obtain ⟨t,ht,_⟩ := outside 0
    obtain ⟨v,tv⟩ := no_isolated G hn hs t
    have nt : t ≠ v := fun e => G.loopless v (e ▸ tv)
    rcases cover_seven bound inj t v nt with ⟨i,e⟩ | ⟨i,rfl⟩
    · exact (ht i e).elim
    · obtain ⟨w,hw,far⟩ := outside i
      have eq : t = w := Classical.byContradiction (fun ne =>
        (cover_seven bound inj t w ne).elim (fun ⟨j,e⟩ => ht j e) (fun ⟨j,e⟩ => hw j e))
      subst w
      exact (far (near_step G (Or.inr (G.symm tv)))).elim
  · refine ⟨s,inj,fun i j => ?_⟩
    simpa [pattern,hi,ho,Consecutive] using adj i j

#print axioms two_far
#print axioms squco_has_P6_le_seven

end SqucoChromatic.Base

