import SqucoChromatic.Base

namespace SqucoChromatic

open Base

variable {n k : Nat} (G : SimpleGraph n)

structure ProperColoring (k : Nat) where
  color : Fin n → Fin k
  proper : ∀ x y, G.adj x y → color x ≠ color y

def Colorable (k : Nat) := Nonempty (ProperColoring G k)
abbrev IsKColorable := @Colorable

/-- Indexed vertex sets. Each condition includes distinctness of the vertices. -/
def IsClique (s : Fin k → Fin n) := ∀ i j, i ≠ j → G.adj (s i) (s j)
def HasClique (k : Nat) := ∃ s : Fin k → Fin n, IsClique G s
def IsTwoPacking (s : Fin k → Fin n) := ∀ i j, i ≠ j → ¬ Near G (s i) (s j)

theorem clique_iff_twoPacking_image {p : Permutation n} (h : FarMap G p)
    (s : Fin k → Fin n) : IsClique G (p.f ∘ s) ↔ IsTwoPacking G s :=
  ⟨fun c i j d => (h ..).mp (c i j d), fun c i j d => (h ..).mpr (c i j d)⟩

theorem clique_iff_packing (hs : IsSquco G) :
    HasClique G k ↔ ∃ s : Fin k → Fin n, IsTwoPacking G s := by
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  constructor
  · rintro ⟨s,c⟩
    refine ⟨p.inv ∘ s, (clique_iff_twoPacking_image G h _).mp ?_⟩
    simpa [IsClique, Function.comp_def, p.right] using c
  · rintro ⟨s,c⟩
    exact ⟨_, (clique_iff_twoPacking_image G h s).mpr c⟩

def IsIndependent (s : Fin k → Fin n) :=
  ∀ i j, i ≠ j → s i ≠ s j ∧ ¬ G.adj (s i) (s j)

theorem square_clique_iff_independent_image (p : Permutation n)
    (h : IsIso (GraphSquare G) (GraphComplement G) p) (s : Fin k → Fin n) :
    IsClique (GraphSquare G) s ↔ IsIndependent G (p.f ∘ s) :=
  ⟨fun c i j d => (h ..).mp (c i j d), fun c i j d => (h ..).mpr (c i j d)⟩

#print axioms square_clique_iff_independent_image

theorem no_true_twins (hn : 2 ≤ n) (h : IsSquco G) {x y}
    (eq : ∀ z, Step G x z ↔ Step G y z) : ¬ G.adj x y := by
  apply nonedge_of_nested_balls G hn h
  rintro z ⟨w,a,b⟩
  exact ⟨w,(eq w).mp a,b⟩

noncomputable def neighbors (x : Fin n) := by
  classical
  exact (List.finRange n).filter (fun y => decide (G.adj x y))

noncomputable def degree (x : Fin n) := (neighbors G x).length

private theorem mem_neighbors {x y} : y ∈ neighbors G x ↔ G.adj x y := by
  classical
  simp [neighbors, List.mem_finRange]

theorem twoPacking_degree_bound (s : Fin k → Fin n) (h : IsTwoPacking G s) :
    ((List.finRange k).map (fun i => degree G (s i) + 1)).sum ≤ n := by
  classical
  let ball i := s i :: neighbors G (s i)
  have mem {i z} : z ∈ ball i → Step G (s i) z := by
    simp [ball, Step, mem_neighbors, eq_comm]
  have nd : ((List.finRange k).flatMap ball).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.nodup_cons.mpr
      exact ⟨fun e => G.loopless _ ((mem_neighbors G).mp e),
        (List.nodup_finRange n).filter _⟩
    · apply (List.nodup_finRange k).imp
      intro i j ne x hx y hy eq
      subst y
      exact h i j ne ⟨x,mem hx,mem hy⟩
  have bound := nd.length_le_of_subset (l₂ := List.finRange n) (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_flatMap,List.length_finRange,ball,List.length_cons,degree] using bound

theorem clique_closedNeighborhood_bound (hs : IsSquco G) (c : HasClique G k)
    (d : Nat) (hm : ∀ x, d ≤ degree G x) : k * (d + 1) ≤ n := by
  obtain ⟨s,h⟩ := (clique_iff_packing G hs).mp c
  have lower (l : List (Fin k)) :
      l.length * (d+1) ≤ (l.map (fun i => degree G (s i)+1)).sum := by
    induction l with
    | nil => simp
    | cons i t ih =>
      simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      have := hm (s i)
      omega
  apply Nat.le_trans _
    (twoPacking_degree_bound G s h)
  simpa using lower (List.finRange k)

#print axioms twoPacking_degree_bound
#print axioms clique_closedNeighborhood_bound

/-- The r+1 copies of each vertex occupy consecutive positions. -/
private def base (r : Nat) (x : Fin (n*(r+1))) : Fin n :=
  ⟨x.val / (r+1), (Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩

private def copy (r : Nat) (x : Fin n) (j : Fin (r+1)) : Fin (n*(r+1)) :=
  ⟨(r+1)*x.val+j.val, by
    have h := Nat.mul_le_mul_left (r+1) x.isLt
    rw [Nat.mul_succ, Nat.mul_comm (r+1) n] at h
    omega⟩

@[simp] private theorem base_copy (r : Nat) (x : Fin n) (j : Fin (r+1)) :
    base r (copy r x j) = x := by
  apply Fin.ext
  simp [base,copy,Nat.mul_add_div, Nat.div_eq_of_lt j.isLt]

private def index (r : Nat) (x : Fin (n*(r+1))) : Fin (r+1) :=
  ⟨x.val % (r+1), Nat.mod_lt _ (by omega)⟩

@[simp] private theorem index_copy (r : Nat) (x : Fin n) (j : Fin (r+1)) :
    index r (copy r x j) = j := by
  apply Fin.ext
  simp [index,copy,Nat.mod_eq_of_lt j.isLt]

@[simp] private theorem copy_base (r : Nat) (x : Fin (n*(r+1))) :
    copy r (base r x) (index r x) = x := Fin.ext (Nat.div_add_mod ..)

def LexIndependent (r : Nat) : SimpleGraph (n*(r+1)) where
  adj x y := G.adj (base r x) (base r y)
  symm := G.symm
  loopless x := G.loopless (base r x)

theorem lex_independent_colorable (r : Nat) :
    Colorable (LexIndependent G r) k ↔ Colorable G k := by
  constructor
  · rintro ⟨c⟩
    refine ⟨⟨fun x => c.color (copy r x 0), fun x y h => c.proper _ _ ?_⟩⟩
    simpa [LexIndependent] using h
  · rintro ⟨c⟩
    exact ⟨⟨fun x => c.color (base r x), fun _ _ h => c.proper _ _ h⟩⟩

private theorem lex_near (r : Nat) (neighbor : ∀ x, ∃ y, G.adj x y)
    (x y : Fin (n*(r+1))) :
    Near (LexIndependent G r) x y ↔ Near G (base r x) (base r y) := by
  constructor
  · rintro ⟨w,a,b⟩
    have proj {u v} : Step (LexIndependent G r) u v → Step G (base r u) (base r v) :=
      fun e => e.elim (fun eq => Or.inl (congrArg _ eq)) Or.inr
    exact ⟨_,proj a,proj b⟩
  · rintro ⟨w,a,b⟩
    rcases a with eq | edge <;> rcases b with eq' | edge'
    · obtain ⟨z,h⟩ := neighbor w
      refine ⟨copy r z 0,Or.inr ?_,Or.inr ?_⟩ <;>
        simpa [LexIndependent,eq,eq'] using h
    · exact ⟨x,Or.inl rfl,Or.inr (by simpa [LexIndependent,eq] using edge')⟩
    · exact ⟨y,Or.inr (by simpa [LexIndependent,eq'] using edge),Or.inl rfl⟩
    · refine ⟨copy r w 0,Or.inr ?_,Or.inr ?_⟩
      · simpa [LexIndependent] using edge
      · simpa [LexIndependent] using edge'

theorem lex_independent_squco (hn : 2 ≤ n) (hs : IsSquco G) (r : Nat) :
    IsSquco (LexIndependent G r) := by
  obtain ⟨p,h⟩ := (squco_iff_dist_ge_three G).mp hs
  apply (squco_iff_dist_ge_three _).mpr
  let lift (f : Fin n → Fin n) (x : Fin (n*(r+1))) := copy r (f (base r x)) (index r x)
  let q : Permutation (n*(r+1)) := ⟨lift p.f,lift p.inv,
    by simp [lift,p.left], by simp [lift,p.right]⟩
  exact ⟨q, fun x y => by
    rw [lex_near G r (no_isolated G hn hs)]
    simpa [LexIndependent,q,lift] using h (base r x) (base r y)⟩

#print axioms lex_independent_colorable
#print axioms lex_independent_squco

private def offsets : List Nat := [4,5,8,10,31,33,36,37]
private def rel (x y : Fin 41) := (y.val + 41 - x.val) % 41 ∈ offsets

def C41 : SimpleGraph 41 where
  adj := rel
  symm := by unfold rel offsets; decide +kernel
  loopless := by unfold rel offsets; decide +kernel

set_option synthInstance.maxSize 10000
set_option maxSynthPendingDepth 128
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem c41_is_squco : IsSquco C41 := by
  apply (squco_iff_dist_ge_three C41).mpr
  let p : Permutation 41 := ⟨fun x => ⟨7*x.val%41, by omega⟩,
    fun x => ⟨6*x.val%41, by omega⟩, by decide +kernel, by decide +kernel⟩
  refine ⟨p, ?_⟩
  unfold FarMap Near Step C41 rel offsets
  dsimp [p]
  decide +kernel

theorem c41_colorable_4 : Colorable C41 4 := by
  let tab : Vector (Fin 4) 41 := #v[0,2,1,0,2,1,0,2,3,0,2,3,0,2,3,0,1,3,0,1,3,0,1,3,2,1,2,2,1,3,0,1,0,2,1,3,3,1,3,2,1]
  refine ⟨⟨fun i => tab[i], ?_⟩⟩
  unfold C41 rel offsets
  dsimp [tab]
  decide +kernel

private theorem forced : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    b ≠ d → c ≠ d → a = d := by decide +kernel

theorem c41_not_3_colorable : ¬ Colorable C41 3 := by
  rintro ⟨c⟩
  let v (i : Nat) : Fin 41 := ⟨4*i%41, by omega⟩
  have adj1 (i : Nat) : C41.adj (v i) (v (i+1)) := by
    simp only [C41,rel,v,offsets,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have adj2 (i : Nat) : C41.adj (v i) (v (i+2)) := by
    simp only [C41,rel,v,offsets,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have period (i : Nat) : c.color (v i) = c.color (v (i+3)) :=
    forced _ _ _ _ (c.proper _ _ (adj1 i)) (c.proper _ _ (adj2 i))
      (c.proper _ _ (adj1 (i+1))) (c.proper _ _ (adj2 (i+1))) (c.proper _ _ (adj1 (i+2)))
  have rep (j : Nat) : c.color (v 0) = c.color (v (3*j)) := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (period (3*j))
  exact c.proper _ _ (adj1 0) (rep 14)

theorem c41_triangle : HasClique C41 3 := by
  refine ⟨fun i => ⟨4*i.val, by omega⟩, ?_⟩
  unfold IsClique C41 rel offsets
  decide +kernel

theorem c41_no_four_clique : ¬ HasClique C41 4 := by
  rintro ⟨s,h⟩
  have check : ∀ a b, C41.adj a b → ∀ c, C41.adj a c → C41.adj b c → ∀ d,
      C41.adj a d → C41.adj b d → ¬ C41.adj c d := by
    simp only [C41, rel, offsets]
    decide +kernel
  exact check _ _ (h 0 1 (by decide)) _ (h 0 2 (by decide)) (h 1 2 (by decide)) _
    (h 0 3 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))

#print axioms clique_iff_twoPacking_image
#print axioms clique_iff_packing
#print axioms no_true_twins
#print axioms c41_is_squco
#print axioms c41_colorable_4
#print axioms c41_not_3_colorable
#print axioms c41_triangle
#print axioms c41_no_four_clique

namespace Counting

def total (l : List α) (f : α → Int) := (l.map f).sum
private theorem plus (l : List α) (f g : α → Int) :
    total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp_all [total,Int.add_assoc,Int.add_left_comm]

private theorem scale (l : List α) (t : Int) (f : α → Int) :
    total l (fun i => t*f i) = t * total l f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simpa [total,Int.mul_add] using congrArg (t*f a + ·) ih

private theorem swap (l : List α) (u : List β) (f : α → β → Int) :
    total l (fun a => total u (f a)) = total u (fun b => total l (fun a => f a b)) := by
  induction l with
  | nil => simp [total,List.map_const',List.sum_replicate_int]
  | cons a l ih => simpa [total,plus] using
      (congrArg (total u (f a) + ·) ih).trans (plus u (f a) _).symm

private theorem monoTotal (l : List α) {f g : α → Int} (h : ∀ i ∈ l, f i ≤ g i) :
    total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons a l ih => exact Int.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem constant (l : List α) (t : Int) : total l (fun _ => t) = l.length*t := by
  simp [total,List.map_const',List.sum_replicate_int]

private theorem single [DecidableEq α] (l : List α) (nd : l.Nodup) (a : α) (v : Int) :
    total l (fun b => if b=a then v else 0) = if a ∈ l then v else 0 := by
  induction l with
  | nil => simp [total]
  | cons b l ih =>
    rw [List.nodup_cons] at nd
    change (if b=a then v else 0) + total l (fun b => if b=a then v else 0) = _
    rw [ih nd.2]
    by_cases h : b=a <;> simp_all [eq_comm]

/-- An integral vector at each vertex. Negative inner products on nonedges
bound the size of each color class by positivity of a squared norm. -/
theorem gram_independent_bound {n : Nat} (G : SimpleGraph n) (u : List β)
    (w : Fin n → β → Int) (D T : Int) (cap : Nat) (pos : 0 < T) (gap : D < cap*T)
    (inner : ∀ a b, ¬ G.adj a b → total u (fun x => w a x*w b x) ≤
      (if b=a then D+T else 0) + (-T))
    (l : List (Fin n)) (nd : l.Nodup) (indep : ∀ a ∈ l, ∀ b ∈ l, ¬ G.adj a b) :
    l.length ≤ cap := by
  apply Classical.byContradiction
  intro bad
  have row (a) (ha : a ∈ l) : total l (fun b => total u (fun x => w a x*w b x)) ≤
      D+T + l.length*(-T) := by
    apply Int.le_trans (monoTotal l (fun b hb => inner a b (indep a ha b hb))) _
    rw [plus,single _ nd,ite_eq_left ha,constant]
    exact Int.le_refl _
  have upper := monoTotal l row
  rw [constant] at upper
  have expand (a) : total l (fun b => total u (fun x => w a x*w b x)) =
      total u (fun x => w a x * total l (fun b => w b x)) := by
    rw [swap]
    simp only [scale]
  rw [congrArg (total l) (funext expand),swap] at upper
  have collapse (x : β) : total l (fun a => w a x * total l (fun b => w b x)) =
      total l (fun a => w a x) * total l (fun a => w a x) := by
    simpa only [Int.mul_comm] using scale l (total l (fun b => w b x)) (fun a => w a x)
  rw [congrArg (total u) (funext collapse)] at upper
  have nonneg : 0 ≤ total u (fun x => total l (fun a => w a x) * total l (fun a => w a x)) := by
    have hh := monoTotal u (f := fun _ => 0) (g := fun x => total l (fun a => w a x)*total l (fun a => w a x))
      (fun x _ => by let z := total l (fun a => w a x); change 0 ≤ z*z; by_cases h : 0 ≤ z; exact Int.mul_nonneg h h; exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega))
    simpa [constant] using hh
  have len : (cap : Int)+1 ≤ (l.length : Int) := by omega
  have prod := Int.mul_le_mul_of_nonneg_right len (Int.le_of_lt pos)
  have neg : D+T + l.length*(-T) < 0 := by rw [Int.add_mul,Int.one_mul] at prod; rw [Int.mul_neg]; omega
  have := Int.mul_neg_of_pos_of_neg (show (0:Int) < l.length by omega) neg
  omega

theorem gram_color_obstruction {n k : Nat} (G : SimpleGraph n) (u : List β)
    (w : Fin n → β → Int) (D T : Int) (cap : Nat) (pos : 0 < T) (gap : D < cap*T)
    (inner : ∀ a b, ¬ G.adj a b → total u (fun x => w a x*w b x) ≤
      (if b=a then D+T else 0) + (-T))
    (large : k*cap < n) : ¬ Colorable G k := by
  rintro ⟨c⟩
  let vertices := List.finRange n
  let colors := List.finRange k
  let cls (j : Fin k) := vertices.filter (fun a => c.color a == j)
  have bound (j : Fin k) : (cls j).length ≤ cap := by
    apply gram_independent_bound G u w D T cap pos gap inner _ ((List.nodup_finRange n).filter _)
    intro a ha b hb adj
    have h₁ : c.color a = j := by simpa [cls,vertices,List.mem_finRange] using ha
    have h₂ : c.color b = j := by simpa [cls,vertices,List.mem_finRange] using hb
    exact c.proper a b adj (h₁.trans h₂.symm)
  let indicator (j : Fin k) (a : Fin n) : Int := if j=c.color a then 1 else 0
  have size (j : Fin k) : total vertices (indicator j) = ((cls j).length : Int) := by
    change total vertices _ = ((vertices.filter _).length : Int)
    induction vertices with
    | nil => simp [total]
    | cons a l ih =>
      by_cases h : c.color a=j
      · simp only [List.filter_cons,beq_iff_eq.mpr h,ite_true,List.length_cons]
        change (if j=c.color a then (1:Int) else 0) + total l (indicator j) = _
        rw [ite_eq_left h.symm,ih]
        omega
      · have hn : ¬ j=c.color a := Ne.symm h
        simpa [List.filter_cons,h,hn,indicator,total] using ih
  have upper := monoTotal colors (f := fun j => total vertices (indicator j)) (g := fun _ => (cap:Int))
    (fun j _ => by rw [size]; exact Int.ofNat_le.mpr (bound j))
  rw [swap,constant] at upper
  have unit (a : Fin n) : total colors (fun j => indicator j a) = 1 := by
    simpa [indicator,colors,List.mem_finRange] using single (List.finRange k) (List.nodup_finRange k) (c.color a) 1
  have all := congrArg (total vertices) (funext unit)
  rw [all,constant] at upper
  simp [vertices,colors] at upper
  omega

theorem total_permutation {n} (p : Permutation n) (f : Fin n → Int) :
    total (List.finRange n) (fun x => f (p.f x)) = total (List.finRange n) f := by
  let l := List.finRange n
  have nd : (l.map p.f).Nodup := (List.nodup_finRange n).map _ (fun a b ne eq =>
    ne (by simpa only [p.left] using congrArg p.inv eq))
  have perm : (l.map p.f).Perm l := by
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    simp only [List.mem_map,l,List.mem_finRange,true_and,iff_true]
    exact ⟨p.inv x,p.right x⟩
  have sums {s t : List Int} (p : s.Perm t) : s.sum=t.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => exact Int.add_left_comm ..
    | trans _ _ h j => exact h.trans j
  simpa only [total,List.map_map,Function.comp_def,l] using sums (perm.map f)

#print axioms gram_independent_bound
#print axioms gram_color_obstruction
#print axioms total_permutation

private theorem ltTotal (l : List α) {f g : α → Int}
    (h : ∀ a ∈ l, f a ≤ g a) (strict : ∃ a ∈ l, f a < g a) : total l f < total l g := by
  induction l with
  | nil => simp at strict
  | cons a l ih =>
    obtain ⟨b,hb,lt⟩ := strict
    have tail := monoTotal l (fun a ha => h a (by simp [ha]))
    have head := h a (by simp)
    change f a + total l f < g a + total l g
    rcases List.mem_cons.mp hb with rfl | mem
    · omega
    · have := ih (fun a ha => h a (by simp [ha])) ⟨_,mem,lt⟩
      omega

/-- The finite square-complementary graphs on a fixed labelled vertex set form
an antichain under inclusion of their edge sets. -/
theorem squco_spanning_antichain (H : SimpleGraph n) (gs : IsSquco G) (hs : IsSquco H)
    (sub : ∀ x y, G.adj x y → H.adj x y) : ∀ x y, H.adj x y → G.adj x y := by
  classical
  obtain ⟨p,hp⟩ := (squco_iff_dist_ge_three G).mp gs
  obtain ⟨q,hq⟩ := (squco_iff_dist_ge_three H).mp hs
  let r : Permutation n := ⟨fun x => p.f (q.inv x), fun x => q.f (p.inv x),
    by simp [p.left,q.right], by simp [p.right,q.left]⟩
  have liftStep {x y} : Step G x y → Step H x y := fun e => e.elim Or.inl (fun a => Or.inr (sub _ _ a))
  have transport (x y) (a : H.adj x y) : G.adj (r.f x) (r.f y) := by
    apply (hp ..).mpr
    rintro ⟨w,c,d⟩
    exact (hq (q.inv x) (q.inv y)).mp (by simpa only [q.right] using a) ⟨w,liftStep c,liftStep d⟩
  let l := List.finRange n
  let g (x y) : Int := if G.adj x y then 1 else 0
  let h (x y) : Int := if H.adj x y then 1 else 0
  have le (x y) : g x y ≤ h x y := by
    by_cases e : G.adj x y
    · simp [g,h,e,sub x y e]
    · by_cases b : H.adj x y <;> simp [g,h,e,b]
  have reverse (x y) : h x y ≤ g (r.f x) (r.f y) := by
    by_cases e : H.adj x y
    · simp [g,h,e,transport x y e]
    · by_cases b : G.adj (r.f x) (r.f y) <;> simp [g,h,e,b]
  have row (x) : total l (h x) ≤ total l (g (r.f x)) := by
    have b := monoTotal l (fun y _ => reverse x y)
    rwa [total_permutation r (g (r.f x))] at b
  have upper := monoTotal l (fun x _ => row x)
  rw [total_permutation r (fun x => total l (g x))] at upper
  change total l (fun x => total l (h x)) ≤ total l (fun x => total l (g x)) at upper
  intro x y a
  apply Classical.byContradiction
  intro miss
  have lt : g x y < h x y := by simp [g,h,miss,a]
  have ltRow := ltTotal l (fun z _ => le x z) ⟨y,List.mem_finRange _,lt⟩
  have := ltTotal l (fun z _ => monoTotal l (fun v _ => le z v)) ⟨x,List.mem_finRange _,ltRow⟩
  omega

#print axioms squco_spanning_antichain

end Counting

namespace Cyclic257

abbrev F := Fin 257

/-- Bit d is set exactly for the 32 connection differences. -/
private def edge (d : F) := Nat.testBit 189079138920338239249644396606077564713242317944326905767747859547107140796694 d.val = true
private def closed (d : F) := d=0 ∨ edge d

def graph : SimpleGraph 257 where
  adj x y := edge (y-x)
  symm := by
    intro x y h
    have neg : ∀ d : F, edge d → edge (-d) := by unfold edge; decide +kernel
    have eq : x-y = -(y-x) := by grind
    exact eq ▸ neg _ h
  loopless x := by have eq : x-x=0 := by grind
                   rw [eq]; unfold edge; decide +kernel

theorem c257_subgroup_adjacency (x y : F) : graph.adj x y ↔ (y-x).val^32 % 257 = 1 := by
  have table : ∀ d : F, edge d ↔ d.val^32 % 257 = 1 := by unfold edge; decide +kernel
  exact table _
#print axioms c257_subgroup_adjacency


private theorem sub_shift (a b c : F) : (c-a)-(b-a)=c-b := by
  grind

private theorem step (x y : F) : Step graph x y ↔ closed (y-x) := by
  apply or_congr _ Iff.rfl
  have eq : ∀ a b : F, (a=b) ↔ b-a=0 := by grind
  exact eq ..

private def ball (d : F) := ∃ u : F, closed u ∧ closed (u-d)
private theorem near (x y : F) : Near graph x y ↔ ball (y-x) := by
  constructor
  · rintro ⟨w,a,b⟩
    exact ⟨w-x,(step ..).mp a, by simpa only [sub_shift] using (step ..).mp b⟩
  · rintro ⟨u,a,b⟩
    have h : (x+u)-x=u := by grind
    refine ⟨x+u,(step ..).mpr (by simpa only [h] using a),(step ..).mpr ?_⟩
    rwa [← sub_shift x,h]

theorem c257_is_squco : IsSquco graph := by
  let p : Permutation 257 := ⟨(7*·),(147*·),by decide +kernel,by decide +kernel⟩
  apply (squco_iff_dist_ge_three graph).mpr
  refine ⟨p,fun x y => ?_⟩
  rw [near]
  change edge (7*y-7*x) ↔ _
  have lin : ∀ x y : F, 7*y-7*x=7*(y-x) := by grind
  rw [lin]
  have cert : ∀ d : F, edge (7*d) ↔ ¬ball d := by
    unfold edge ball closed edge
    decide +kernel
  exact cert _

theorem c257_five_clique : HasClique graph 5 := by
  let tab : Vector F 5 := #v[0,1,256,16,241]
  refine ⟨fun i => tab[i],?_⟩
  simp only [IsClique,graph,tab,edge]
  decide +kernel

private def weight (i : F) : Int :=
  match ((1340156564150296629767821718048324227992276529629797800683356249189326261484262390601774349166475176633156488085357332371951439081818873294135509921541406445895108160285251258854150582166575045579523712474732313200018744282885182301100878224288476047483587778591584863080352892701097830522442823452445530081144 : Nat) >>> (4*i.val)) % 16 with
  | 0 => -8922
  | 1 => -5364
  | 2 => -3369
  | 3 => -2712
  | 4 => -2606
  | 5 => -1046
  | 6 => -120
  | 7 => 17256
  | _ => 220279

private theorem translated (a : F) (f : F → Int) :
    Counting.total (List.finRange 257) (fun x => f (x-a)) =
    Counting.total (List.finRange 257) f := by
  exact Counting.total_permutation ⟨(·-a),(·+a),by grind,by grind⟩ f

private def CorrOK (d : F) := ¬edge d →
    Counting.total (List.finRange 257) (fun z : F => weight z*weight (z-d)) ≤
      (if d=0 then (62370804977+1493508022 : Int) else 0) + (-1493508022)

private def Rows : Nat → Prop
  | 0 => True
  | i+1 => (∀ j : Fin 16, CorrOK (Fin.ofNat 257 (16*i+j.val))) ∧ Rows i

private theorem rows0 : Rows 0 := True.intro
private theorem rows1 : Rows 1 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows0⟩
private theorem rows2 : Rows 2 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows1⟩
private theorem rows3 : Rows 3 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows2⟩
private theorem rows4 : Rows 4 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows3⟩
private theorem rows5 : Rows 5 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows4⟩
private theorem rows6 : Rows 6 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows5⟩
private theorem rows7 : Rows 7 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows6⟩
private theorem rows8 : Rows 8 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows7⟩
private theorem rows9 : Rows 9 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows8⟩
private theorem rows10 : Rows 10 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows9⟩
private theorem rows11 : Rows 11 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows10⟩
private theorem rows12 : Rows 12 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows11⟩
private theorem rows13 : Rows 13 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows12⟩
private theorem rows14 : Rows 14 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows13⟩
private theorem rows15 : Rows 15 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows14⟩
private theorem rows16 : Rows 16 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows15⟩
private theorem rows17 : Rows 17 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows16⟩
private theorem getRow {m : Nat} (rows : Rows m) {i : Nat} (hi : i<m) (j : Fin 16) :
    CorrOK (Fin.ofNat 257 (16*i+j.val)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i; exact rows.1 j
    · exact ih rows.2 (by omega)

private theorem corr (d : F) : CorrOK d := by
  have h := getRow rows17 (i := d.val/16) (by omega) (⟨d.val%16,by omega⟩ : Fin 16)
  have eq : Fin.ofNat 257 (16*(d.val/16)+d.val%16) = d := by
    apply Fin.ext; simp [Fin.ofNat]; omega
  exact eq ▸ h

private def vector (a x : Fin 257) := weight (x-a)

private theorem gram : ∀ a b, ¬ graph.adj a b → Counting.total (List.finRange 257) (fun x => vector a x*vector b x) ≤
    (if b=a then (62370804977+1493508022 : Int) else 0) + (-1493508022) := by
  intro a b h
  let d := b-a
  have nonedge : ¬edge d := h
  have eq : (d=0) ↔ b=a := by
    change b-a=0 ↔ b=a
    have test : ∀ i j : F, i-j=0 ↔ i=j := by grind
    exact test ..
  have tr := translated a (fun z : F => weight (z)*weight (z-d))
  simp only [d,sub_shift] at tr
  change Counting.total _ (fun x => weight (x-a)*weight (x-b)) ≤ _
  rw [tr]
  simpa only [eq] using corr d nonedge

theorem c257_independence_bound (l : List (Fin 257)) (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, ¬graph.adj a b) : l.length ≤ 42 :=
  Counting.gram_independent_bound graph (List.finRange 257) vector 62370804977 1493508022 42
    (by decide) (by decide) gram l nd h

theorem c257_not_6_colorable : ¬ Colorable graph 6 :=
  Counting.gram_color_obstruction graph (List.finRange 257) vector 62370804977 1493508022 42
    (by decide) (by decide) gram (by decide)

#print axioms c257_independence_bound

theorem c257_colorable_10 : Colorable graph 10 := by
  let m (x : F) := (230 : F)*x
  refine ⟨⟨fun x => ⟨(m x).val/27,by omega⟩,fun x y adj same => ?_⟩⟩
  have bounds : ∀ d : F, edge d → 27 ≤ (m d).val ∧ (m d).val ≤ 230 := by
    unfold edge; dsimp [m]; decide +kernel
  have h := bounds (y-x) adj
  have lin : m (y-x) = m y-m x := by dsimp [m]; grind
  rw [lin] at h
  have eq : (m x).val/27 = (m y).val/27 := congrArg Fin.val same
  simp only [Fin.sub_def] at h
  omega

#print axioms c257_colorable_10
#print axioms c257_is_squco
#print axioms c257_five_clique
#print axioms c257_not_6_colorable

theorem blowups_not_6_colorable (r : Nat) :
    IsSquco (LexIndependent graph r) ∧ ¬ Colorable (LexIndependent graph r) 6 :=
  ⟨lex_independent_squco graph (by decide) c257_is_squco r,
   fun h => c257_not_6_colorable ((lex_independent_colorable graph r).mp h)⟩

#print axioms blowups_not_6_colorable

end Cyclic257

namespace Plane17

abbrev F := Fin 17
abbrev V := F × F
private def pack (v : V) : Fin 289 := ⟨17*v.1.val+v.2.val, by omega⟩
private def vec (x : Fin 289) : V := (⟨x.val/17,by omega⟩,⟨x.val%17,by omega⟩)
@[simp] private theorem vec_pack (v : V) : vec (pack v) = v := by
  rcases v with ⟨a,b⟩
  apply Prod.ext <;> apply Fin.ext <;> simp [vec, pack] <;> omega
@[simp] private theorem pack_vec (x : Fin 289) : pack (vec x) = x := by
  apply Fin.ext
  simp [vec,pack]
  omega

private def diff (x y : V) : V := (y.1-x.1,y.2-x.2)
private def add (x y : V) : V := (x.1+y.1,x.2+y.2)
private def norm (v : V) : F := v.1*v.1+4*v.1*v.2-3*v.2*v.2
private def edge (v : V) := norm v = 1 ∨ norm v = 16
private def closed (v : V) := v = (0,0) ∨ edge v

def graph : SimpleGraph 289 where
  adj x y := edge (diff (vec x) (vec y))
  symm := by
    intro x y h
    have e : norm (diff (vec y) (vec x)) = norm (diff (vec x) (vec y)) := by
      simp only [norm,diff]; grind
    simpa only [edge,e] using h
  loopless := by unfold edge norm diff vec; dsimp; decide +kernel

private theorem step (x y) : Step graph x y ↔ closed (diff (vec x) (vec y)) := by
  have z : ∀ a b : F, b-a=0 ↔ a=b := by decide +kernel
  have eq : diff (vec x) (vec y) = (0,0) ↔ x=y := by
    constructor
    · intro e
      have eqv : vec x = vec y := Prod.ext ((z ..).mp (congrArg Prod.fst e))
        ((z ..).mp (congrArg Prod.snd e))
      simpa using congrArg pack eqv
    · rintro rfl
      exact Prod.ext ((z ..).mpr rfl) ((z ..).mpr rfl)
  exact or_congr eq.symm Iff.rfl

private def ball (d : V) := ∃ u : Fin 289, closed (vec u) ∧ closed (diff d (vec u))

private theorem near (x y) : Near graph x y ↔ ball (diff (vec x) (vec y)) := by
  have cancel : ∀ a b c : F, (c-a)-(b-a)=c-b := by decide +kernel
  have shift : ∀ a b : F, (a+b)-a=b := by decide +kernel
  have tr (a b c : V) : diff (diff a b) (diff a c) = diff b c :=
    Prod.ext (cancel ..) (cancel ..)
  constructor
  · rintro ⟨w,a,b⟩
    refine ⟨pack (diff (vec x) (vec w)), ?_, ?_⟩
    · simpa using (step ..).mp a
    · simpa only [vec_pack,tr] using (show closed (diff (vec y) (vec w)) from (step ..).mp b)
  · rintro ⟨u,a,b⟩
    let w := pack (add (vec x) (vec u))
    have e : diff (vec x) (vec w) = vec u := by
      simp only [w,vec_pack]
      exact Prod.ext (shift ..) (shift ..)
    refine ⟨w,(step ..).mpr (e ▸ a),(step ..).mpr ?_⟩
    rwa [← tr (vec x),e]

/-- Multiplication by the inverse cube of the chosen primitive field element. -/
private def f (v : V) : V := (15*v.1+4*v.2,7*v.1+9*v.2)
private def g (v : V) : V := (12*v.1+6*v.2,2*v.1+3*v.2)

theorem plane_is_squco : IsSquco graph := by
  let p : Permutation 289 := ⟨fun x => pack (f (vec x)),fun x => pack (g (vec x)),
    by intro x; simp only [vec_pack]; have inv : ∀ a b : F, g (f (a,b)) = (a,b) := by
         unfold f g; dsimp; decide +kernel
       exact (congrArg pack (inv (vec x).1 (vec x).2)).trans (pack_vec x),
    by intro x; simp only [vec_pack]; have inv : ∀ a b : F, f (g (a,b)) = (a,b) := by
         unfold f g; dsimp; decide +kernel
       exact (congrArg pack (inv (vec x).1 (vec x).2)).trans (pack_vec x)⟩
  apply (squco_iff_dist_ge_three graph).mpr
  refine ⟨p,fun x y => ?_⟩
  rw [near]
  change edge (diff (vec (pack (f (vec x)))) (vec (pack (f (vec y))))) ↔ _
  simp only [vec_pack]
  have lin : ∀ a b c d : F, diff (f (a,b)) (f (c,d)) = f (diff (a,b) (c,d)) := by
    intro a b c d; apply Prod.ext <;> simp only [f,diff] <;> grind
  rw [lin (vec x).1 (vec x).2 (vec y).1 (vec y).2]
  have check : ∀ a b : F, edge (f (a,b)) ↔ ¬ ball (a,b) := by
    unfold edge f ball closed diff vec edge norm
    dsimp
    decide +kernel
  exact check ..

private def pt (a b : F) := pack (a,b)

theorem plane_four_clique : HasClique graph 4 := by
  let v : Vector (Fin 289) 4 := #v[pt 0 0, pt 12 4, pt 5 5, pt 7 16]
  refine ⟨fun i => v[i],?_⟩
  unfold IsClique graph edge norm diff vec
  dsimp [v,pt,pack]
  decide +kernel

private theorem sameFourth : ∀ a b c x y : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    a ≠ x → b ≠ x → c ≠ x → a ≠ y → b ≠ y → c ≠ y → x=y := by decide +kernel

theorem plane_not_4_colorable : ¬ Colorable graph 4 := by
  rintro ⟨c⟩
  let q (i : F) := pt (3*i) (2*i)
  let v (i : F) (j : Fin 5) := (#v[pt (3*i-7) (2*i-16),
    pt (3*i+5) (2*i-12), pt (3*i-2) (2*i-11), q i, q (i+1)])[j]
  have edges : ∀ (i : F) (a b : Fin 5), a.val < 3 → a < b → graph.adj (v i a) (v i b) := by
    simp only [graph,v,q,pt,edge,diff,norm,pack,vec]
    decide +kernel
  have eq (i : F) : c.color (q i) = c.color (q (i+1)) :=
    sameFourth _ _ _ _ _
      (c.proper _ _ (edges i 0 1 (by decide) (by decide)))
      (c.proper _ _ (edges i 0 2 (by decide) (by decide)))
      (c.proper _ _ (edges i 1 2 (by decide) (by decide)))
      (c.proper _ _ (edges i 0 3 (by decide) (by decide)))
      (c.proper _ _ (edges i 1 3 (by decide) (by decide)))
      (c.proper _ _ (edges i 2 3 (by decide) (by decide)))
      (c.proper _ _ (edges i 0 4 (by decide) (by decide)))
      (c.proper _ _ (edges i 1 4 (by decide) (by decide)))
      (c.proper _ _ (edges i 2 4 (by decide) (by decide)))
  have rep (i : Nat) : c.color (q 0) = c.color (q (Fin.ofNat 17 i)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : Fin.ofNat 17 (i+1) = Fin.ofNat 17 i + 1 := by apply Fin.ext; simp [Fin.ofNat,Fin.add_def]
      rw [h]
      exact ih.trans (eq _)
  have edge08 : graph.adj (q 0) (q 8) := by
    simp only [q,pt,graph,vec_pack,edge,diff,norm]
    decide +kernel
  exact c.proper _ _ edge08 (rep 8)

#print axioms plane_is_squco
#print axioms plane_four_clique
#print axioms plane_not_4_colorable

private def weight (v : V) : Int :=
  match ((383346713034961372210808007851453943763953752231198236769455125863129598996403945071398066687524196364081864221950886588456447698582515614667050639559448046623889924302639679272201116751218644710100608373300192707652980395690353930995761041441237233659708623830916170323535772434187367790826249228844828934585621716070559415226863307685290736635976 : Nat) >>> (4*(pack v).val)) % 16 with
  | 0 => -9107
  | 1 => -4071
  | 2 => -3853
  | 3 => -3595
  | 4 => -2449
  | 5 => -531
  | 6 => -325
  | 7 => 16848
  | _ => 254944

private def CorrOK (d : Fin 289) := ¬edge (vec d) →
    Counting.total (List.finRange 289) (fun z => weight (vec z)*weight (diff (vec d) (vec z))) ≤
      (if vec d=(0,0) then (80027178076+1527671212 : Int) else 0) + (-1527671212)

private def Rows : Nat → Prop
  | 0 => True
  | i+1 => (∀ j : Fin 16, CorrOK (Fin.ofNat 289 (16*i+j.val))) ∧ Rows i

private theorem rows0 : Rows 0 := True.intro
private theorem rows1 : Rows 1 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows0⟩
private theorem rows2 : Rows 2 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows1⟩
private theorem rows3 : Rows 3 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows2⟩
private theorem rows4 : Rows 4 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows3⟩
private theorem rows5 : Rows 5 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows4⟩
private theorem rows6 : Rows 6 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows5⟩
private theorem rows7 : Rows 7 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows6⟩
private theorem rows8 : Rows 8 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows7⟩
private theorem rows9 : Rows 9 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows8⟩
private theorem rows10 : Rows 10 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows9⟩
private theorem rows11 : Rows 11 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows10⟩
private theorem rows12 : Rows 12 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows11⟩
private theorem rows13 : Rows 13 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows12⟩
private theorem rows14 : Rows 14 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows13⟩
private theorem rows15 : Rows 15 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows14⟩
private theorem rows16 : Rows 16 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows15⟩
private theorem rows17 : Rows 17 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows16⟩
private theorem rows18 : Rows 18 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows17⟩
private theorem rows19 : Rows 19 := ⟨by unfold CorrOK Counting.total edge norm vec; decide +kernel, rows18⟩
private theorem getRow {m : Nat} (rows : Rows m) {i : Nat} (hi : i<m) (j : Fin 16) :
    CorrOK (Fin.ofNat 289 (16*i+j.val)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i; exact rows.1 j
    · exact ih rows.2 (by omega)

private theorem corr (d : Fin 289) : CorrOK d := by
  have h := getRow rows19 (i := d.val/16) (by omega) (⟨d.val%16,by omega⟩ : Fin 16)
  have e : Fin.ofNat 289 (16*(d.val/16)+d.val%16) = d := by
    apply Fin.ext; simp [Fin.ofNat]; omega
  exact e ▸ h

private def vector (a x : Fin 289) := weight (diff (vec a) (vec x))

private theorem gram : ∀ a b, ¬ graph.adj a b → Counting.total (List.finRange 289) (fun x => vector a x*vector b x) ≤
    (if b=a then (80027178076+1527671212 : Int) else 0) + (-1527671212) := by
  intro a b h
  let d := diff (vec a) (vec b)
  let p : Permutation 289 := ⟨fun x => pack (diff (vec a) (vec x)), fun x => pack (add (vec a) (vec x)),
    fun x => by rw [vec_pack]; have e : add (vec a) (diff (vec a) (vec x)) = vec x := by
                  apply Prod.ext <;> simp only [add,diff] <;> grind
                rw [e,pack_vec],
    fun x => by rw [vec_pack]; have e : diff (vec a) (add (vec a) (vec x)) = vec x := by
                  apply Prod.ext <;> simp only [add,diff] <;> grind
                rw [e,pack_vec]⟩
  have tr (x : Fin 289) : diff d (diff (vec a) (vec x)) = diff (vec b) (vec x) := by
    apply Prod.ext <;> simp only [d,diff] <;> grind
  have shift := Counting.total_permutation p (fun z => weight (vec z)*weight (diff d (vec z)))
  simp only [p,vec_pack,tr] at shift
  have eq : d=(0,0) ↔ b=a := by
    constructor
    · intro e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      have v : vec b = vec a := by apply Prod.ext <;> simp only [d,diff] at h₁ h₂ <;> grind
      simpa using congrArg pack v
    · rintro rfl; apply Prod.ext <;> simp only [d,diff] <;> grind
  change Counting.total _ (fun x => weight (diff (vec a) (vec x))*weight (diff (vec b) (vec x))) ≤ _
  rw [shift]
  have check := corr (pack d)
  simp only [CorrOK,vec_pack,eq] at check
  exact check h

theorem plane_independence_bound (l : List (Fin 289)) (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, ¬graph.adj a b) : l.length ≤ 53 :=
  Counting.gram_independent_bound graph (List.finRange 289) vector 80027178076 1527671212 53
    (by decide) (by decide) gram l nd h

theorem plane_not_5_colorable : ¬ Colorable graph 5 :=
  Counting.gram_color_obstruction graph (List.finRange 289) vector 80027178076 1527671212 53
    (by decide) (by decide) gram (by decide)

#print axioms plane_independence_bound

#print axioms plane_not_5_colorable

end Plane17

end SqucoChromatic

