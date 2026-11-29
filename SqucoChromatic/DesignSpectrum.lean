import SqucoChromatic.CoverBounds

namespace SqucoChromatic.DesignSpectrum
open Base

/-- Integer sum over the vertex labels. -/
def sumF {n} (f : Fin n → Int) := Counting.total (List.finRange n) f

private theorem addList (l : List α) (f g : α → Int) :
    Counting.total l (fun x => f x + g x) = Counting.total l f + Counting.total l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp_all [Counting.total,Int.add_assoc,Int.add_left_comm]

private theorem scaleList (l : List α) (a : Int) (f : α → Int) :
    Counting.total l (fun x => a*f x) = a * Counting.total l f := by
  induction l with
  | nil => simp [Counting.total]
  | cons x l ih => simpa [Counting.total,Int.mul_add] using congrArg (a*f x + ·) ih

private theorem swapList (l : List α) (s : List β) (f : α → β → Int) :
    Counting.total l (fun x => Counting.total s (f x)) =
    Counting.total s (fun y => Counting.total l (fun x => f x y)) := by
  induction l with
  | nil => simp [Counting.total,List.map_const',List.sum_replicate_int]
  | cons x l ih => simpa [Counting.total,addList] using
      (congrArg (Counting.total s (f x) + ·) ih).trans (addList s (f x) _).symm

private theorem add {n} (f g : Fin n → Int) : sumF (fun x => f x+g x) = sumF f+sumF g :=
  addList ..
private theorem scale {n} (a : Int) (f : Fin n → Int) : sumF (fun x => a*f x) = a*sumF f :=
  scaleList ..
private theorem swap {n m} (f : Fin n → Fin m → Int) :
    sumF (fun x => sumF (f x)) = sumF (fun y => sumF (fun x => f x y)) := swapList ..
private theorem const {n} (a : Int) : sumF (n := n) (fun _ => a) = n*a := by
  simp [sumF,Counting.total,List.map_const',List.sum_replicate_int]
private theorem nonneg {n} {f : Fin n → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ sumF f := by
  unfold sumF Counting.total
  induction List.finRange n with
  | nil => simp
  | cons x l ih => simpa using Int.add_nonneg (h x) ih

private theorem delta {n} (i : Fin n) (f : Fin n → Int) :
    sumF (fun j => if j=i then f j else 0) = f i := by
  have aux (l : List (Fin n)) (nd : l.Nodup) :
      Counting.total l (fun j => if j=i then f j else 0) = if i ∈ l then f i else 0 := by
    induction l with
    | nil => simp [Counting.total]
    | cons x l ih =>
      rw [List.nodup_cons] at nd
      change (if x=i then f x else 0) + Counting.total l _ = _
      rw [ih nd.2]
      by_cases h : x=i <;> simp_all [eq_comm]
  simpa [sumF,List.mem_finRange] using aux _ (List.nodup_finRange n)

/-- If B is an incidence matrix (rows index blocks), this is its action on a vector. -/
def act {m n} (B : Fin m → Fin n → Int) (v : Fin n → Int) (i : Fin m) :=
  sumF (fun x => B i x * v x)

private theorem gramExpand {m n} (B : Fin m → Fin n → Int) (v : Fin n → Int) :
    sumF (fun i => act B v i * act B v i) =
    sumF (fun x => v x * sumF (fun y => v y * sumF (fun i => B i x * B i y))) := by
  have row (i : Fin m) : act B v i * act B v i =
      sumF (fun x => sumF (fun y => v x * v y * (B i x * B i y))) := by
    unfold act
    rw [← scale]
    congr 1
    funext x
    rw [Int.mul_comm,← scale]
    congr 1
    funext y
    grind
  simp only [row]
  rw [swap]
  congr 1
  funext x
  rw [swap,← scale]
  congr 1
  funext y
  rw [← scale,← scale]
  congr 1
  funext i
  grind

/-- Balanced pair incidences give an exact energy identity on zero-sum vectors.
The diagonal count is a+b and the off-diagonal count is b. -/
theorem design_energy {m n} (B : Fin m → Fin n → Int) (a b : Int)
    (pairs : ∀ x y, sumF (fun i => B i x * B i y) = (if y=x then a else 0)+b)
    (v : Fin n → Int) (center : sumF v = 0) :
    sumF (fun i => act B v i * act B v i) = a*sumF (fun x => v x*v x) := by
  rw [gramExpand]
  have row (x : Fin n) :
      sumF (fun y => v y * sumF (fun i => B i x * B i y)) = a*v x := by
    have eq (y) : v y * sumF (fun i => B i x * B i y) =
        (if y=x then a*v y else 0) + b*v y := by rw [pairs]; split <;> grind
    simp only [eq]
    rw [add,delta,scale,center]; grind
  simp only [row]
  rw [← scale]
  congr 1
  funext x
  grind

private theorem sq (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem monotone {n} {f g : Fin n → Int} (h : ∀ x, f x ≤ g x) : sumF f ≤ sumF g := by
  have z := nonneg (f := fun x => g x + (-1)*f x) (fun x => by have := h x; omega)
  rw [add,scale] at z
  omega

private theorem largest {n k} (col : Fin n → Fin k) (hn : 0 < n) :
    ∃ i, (n : Int) ≤ k*sumF (fun x => if i=col x then 1 else 0) := by
  apply Classical.byContradiction
  intro no
  let mass (i : Fin k) := sumF (fun x => if i=col x then 1 else 0)
  have bound (i) : (k : Int)*mass i ≤ n-1 := by
    have h : ¬ (n : Int) ≤ k*mass i := fun le => no ⟨i,le⟩
    omega
  have total : sumF mass = n := by
    unfold mass
    rw [swap]
    simp only [delta (f := fun _ => 1), const,Int.mul_one]
  have h := monotone bound
  rw [scale,total,const] at h
  have pos := (col ⟨0,hn⟩).isLt
  grind

/-- Integral Hoffman inequality from a bound on squared adjacency energy.
The conclusion is the squared form of d ≤ (k-1) sqrt(a). -/
theorem coloring_energy_bound {n k} (G : SimpleGraph n) (hn : 0 < n) [DecidableRel G.adj]
    (A : Fin n → Fin n → Int) (indicator : ∀ x y, A x y = if G.adj x y then 1 else 0)
    (d a : Int) (hd : 0 ≤ d) (ha : 0 ≤ a) (regular : ∀ x, sumF (A x) = d)
    (energy : ∀ v : Fin n → Int, sumF v = 0 →
      sumF (fun x => act A v x * act A v x) ≤ a*sumF (fun x => v x*v x))
    (hc : Colorable G k) : d*d ≤ ((k : Int)-1)*((k : Int)-1)*a := by
  classical
  obtain ⟨c⟩ := hc
  obtain ⟨j,heavy⟩ := largest c.color hn
  let u (x : Fin n) : Int := if j = c.color x then 1 else 0
  let m := sumF u
  let v (x : Fin n) := (n : Int)*u x + (-m)
  have heavy' : (n : Int) ≤ k*m := heavy
  have hp : 0 < m := by
    apply Classical.byContradiction
    intro no
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int) ≤ k by omega) (show m ≤ 0 by omega)
    omega
  have uv (x) : u x * u x = u x := by unfold u; split <;> decide
  have center : sumF v = 0 := by unfold v; rw [add,scale,const]; change _*m+_ = _; grind
  have norm : sumF (fun x => v x*v x) = n*m*(n-m) := by
    have row (x) : v x*v x = ((n : Int)*n-2*n*m)*u x + m*m := by
      have := uv x; unfold v; grind
    simp only [row,add,scale,const]; change _*m+_ = _; grind
  have sym (x y) : A x y = A y x := by
    simp only [indicator]; split <;> split <;> grind [G.symm]
  have colsum (y) : sumF (fun x => A x y) = d := by
    rw [show (fun x => A x y) = A y from funext (fun x => sym x y),regular]
  have avsum : sumF (act A v) = 0 := by
    unfold act; rw [swap]
    have row (y) : sumF (fun x => A x y * v y) = d*v y := by
      simp only [Int.mul_comm _ (v y),scale,colsum] <;> grind
    simp only [row,scale,center,Int.mul_zero]
  have same (x) : u x * act A u x = 0 := by
    rw [act,← scale]
    have row (y) : u x * (A x y * u y) = 0 := by
      rw [indicator]; unfold u; split <;> split <;> split <;> first | grind [c.proper] | rfl
    simp only [row,const,Int.mul_zero]
  have av (x) : act A v x = n * act A u x + (-m)*d := by
    have row (y) : A x y*v y = (n : Int)*(A x y*u y) + (-m)*A x y := by unfold v; grind
    simp only [act,row,add,scale,regular]
  have cross : sumF (fun x => v x*act A v x) = -(n*d*m*m) := by
    have row (x) : v x*act A v x = (-(n*d*m))*u x + (-m)*act A v x := by
      have h := same x
      have e := av x
      unfold v at *
      grind
    simp only [row,add,scale,avsum]; change _*m+_ = _; grind
  let t : Int := k-1
  let z x := t*act A v x + d*v x
  have row (x) : z x*z x = t*t*(act A v x * act A v x) +
      (2*t*d*(v x*act A v x) + d*d*(v x*v x)) := by unfold z; grind
  have positive := nonneg (fun x => sq (z x))
  simp only [row,add,scale,cross,norm] at positive
  have upper := Int.mul_le_mul_of_nonneg_left (energy v center) (sq t)
  rw [norm] at upper
  have first : 0 ≤ (t*t*a+d*d)*(n-m) - 2*t*d*d*m := by
    have e : 0 ≤ ((n : Int)*m)*((t*t*a+d*d)*(n-m) - 2*t*d*d*m) := by grind
    exact Int.nonneg_of_mul_nonneg_right e (Int.mul_pos (by omega) hp)
  have kpos := (c.color ⟨0,hn⟩).isLt
  by_cases hk : k = 1
  · have ht : t=0 := by simp [t,hk]
    -- A one-colorable graph has no edges.
    have empty (y) : A ⟨0,hn⟩ y = 0 := by
      rw [indicator,ite_eq_right]; intro edge
      exact c.proper _ _ edge (Fin.ext (by have h := (c.color y).isLt; omega))
    have zero := regular ⟨0,hn⟩
    simp only [show A ⟨0,hn⟩ = fun _ => 0 from funext empty,const,Int.mul_zero] at zero
    subst d; grind
  have pos : 0 < t*m := Int.mul_pos (by dsimp [t]; omega) hp
  have hcoef := Int.add_nonneg (Int.mul_nonneg (sq t) ha) (sq d)
  have hle := Int.mul_le_mul_of_nonneg_left (show (n : Int)-m ≤ t*m by dsimp [t]; grind) hcoef
  have final : d*d*(t*m) ≤ (t*t*a)*(t*m) := by grind
  exact Int.le_of_mul_le_mul_right final pos

#print axioms design_energy
#print axioms coloring_energy_bound
section Affine
open Lean.Grind

/-- Coordinates of the finite field on the repository's finite vertex set. -/
structure FieldLabels (F : Type) (q : Nat) where
  read : Fin q → F
  idx : F → Fin q
  read_idx : ∀ x, read (idx x) = x
  idx_read : ∀ i, idx (read i) = i

variable {F : Type} [Field F] {q d : Nat} (E : FieldLabels F q)

private def fieldSum (f : F → Int) := sumF (fun x => f (E.read x))

private theorem affine_sum (f : F → Int) (a b : F) (ha : a ≠ 0) :
    fieldSum E (fun x => f (a*x+b)) = fieldSum E f := by
  let p : Permutation q := ⟨fun x => E.idx (a*E.read x+b),
    fun x => E.idx (a⁻¹*(E.read x-b)),?_,?_⟩
  case refine_1 =>
    intro x; simp only [E.read_idx]
    have inv := Field.inv_mul_cancel ha
    have eq : a⁻¹*(a*E.read x+b-b) = E.read x := by grind
    rw [eq,E.idx_read]
  case refine_2 =>
    intro x; simp only [E.read_idx]
    have inv := Field.mul_inv_cancel ha
    have eq : a*(a⁻¹*(E.read x-b))+b = E.read x := by grind
    rw [eq,E.idx_read]
  simpa only [p,E.read_idx,fieldSum,sumF] using
    Counting.total_permutation p (fun x => f (E.read x))

private theorem translate_sum (f : F → Int) (b : F) :
    fieldSum E (fun x => f (x+b)) = fieldSum E f := by
  simpa only [Semiring.one_mul] using affine_sum E f 1 b (Ne.symm Field.zero_ne_one)

/-- Over all affine maps x ↦ tx+b (including t=0), distinct inputs have
zero correlation for a centered observable. -/
private theorem affine_pair [DecidableEq F] (v : F → Int) (zero : fieldSum E v = 0) (s u : F) :
    fieldSum E (fun t => fieldSum E (fun b => v (b+t*s)*v (b+t*u))) =
      if u=s then q * fieldSum E (fun b => v b*v b) else 0 := by
  by_cases h : u=s
  · subst u
    have row (t : F) := translate_sum E (fun b => v b*v b) (t*s)
    simp only [row,ite_true]
    exact const _
  · have move (t : F) : fieldSum E (fun b => v (b+t*s)*v (b+t*u)) =
        fieldSum E (fun b => v b*v (b+t*(u-s))) := by
      have eq (b : F) : b+t*s+t*(u-s)=b+t*u := by grind
      simpa only [eq] using translate_sum E (fun b => v b*v (b+t*(u-s))) (t*s)
    have nz : u-s ≠ 0 := by intro e; exact h (by grind)
    have inner (b : F) : fieldSum E (fun t => v b*v (b+t*(u-s))) = 0 := by
      have eq (t : F) : b+t*(u-s)=(u-s)*t+b := by grind
      simp only [eq,fieldSum,scale]
      change v b * fieldSum E (fun t => v ((u-s)*t+b)) = 0
      rw [affine_sum E _ _ _ nz,zero,Int.mul_zero]
    simp only [move,ite_eq_right h]
    unfold fieldSum
    rw [swap]
    change sumF (fun i => fieldSum E (fun t => v (E.read i)*v (E.read i+t*(u-s)))) = _
    simp only [inner,const,Int.mul_zero]

private def sample (s : Fin d → F) (v : F → Int) (t b : F) :=
  sumF (fun i => v (b+t*s i))

private theorem affine_moment (s : Fin d → F) (inj : ∀ i j, s i=s j → i=j)
    (v : F → Int) (zero : fieldSum E v = 0) :
    fieldSum E (fun t => fieldSum E (fun b => sample s v t b * sample s v t b)) =
      d*(q*fieldSum E (fun b => v b*v b)) := by
  classical
  let norm := fieldSum E (fun b => v b*v b)
  have row (t b : F) : sample s v t b * sample s v t b =
      sumF (fun i => sumF (fun j => v (b+t*s i)*v (b+t*s j))) := by
    simp only [sample,scale]
    have a (i : Fin d) : v (b+t*s i) * sumF (fun j => v (b+t*s j)) =
        sumF (fun j => v (b+t*s j)) * v (b+t*s i) := Int.mul_comm ..
    simp only [a,scale]
  have rearrange {n m} (f : Fin q → Fin q → Fin n → Fin m → Int) :
      sumF (fun t => sumF (fun b => sumF (fun i => sumF (f t b i)))) =
      sumF (fun i => sumF (fun j => sumF (fun t => sumF (fun b => f t b i j)))) := by
    have step (t) := swap (fun b i => sumF (f t b i))
    simp only [step]; rw [swap]
    congr 1; funext i
    have step' (t) := swap (fun b j => f t b i j)
    simp only [step']; rw [swap]
  simp only [fieldSum,row]
  rw [rearrange]
  have pair (i j : Fin d) :
      fieldSum E (fun t => fieldSum E (fun b => v (b+t*s i)*v (b+t*s j))) =
        if j=i then q*norm else 0 := by
    rw [affine_pair E v zero]
    have iff : s j=s i ↔ j=i := ⟨inj j i,congrArg s⟩
    simp only [iff,norm]
  change sumF (fun i => sumF (fun j => fieldSum E (fun t => fieldSum E
    (fun b => v (b+t*s i)*v (b+t*s j))))) = _
  simp only [pair,delta (f := fun _ => (q:Int)*norm),const]
  rfl

private theorem partial_sum {s : Fin d → Fin q} (inj : ∀ i j, s i = s j → i=j)
    (z : Fin q) (nz : ∀ i, s i ≠ z) (f : Fin q → Int) (pos : ∀ x, 0 ≤ f x) :
    f z + sumF (fun i => f (s i)) ≤ sumF f := by
  let L x := sumF (fun i => if x=s i then f x else 0)
  have row (x) : (if x=z then f x else 0) + L x ≤ f x := by
    by_cases hit : ∃ i, x=s i
    · obtain ⟨i,rfl⟩ := hit
      have iff (j) : s i=s j ↔ j=i := ⟨fun h => (inj _ _ h).symm, fun h => h ▸ rfl⟩
      simp only [L,iff,delta (f := fun _ => f (s i)),ite_eq_right (nz i),Int.zero_add,Int.le_refl]
    · have none (i) : x ≠ s i := fun e => hit ⟨i,e⟩
      simp only [L,ite_eq_right (none _),const,Int.mul_zero,Int.add_zero]
      split <;> grind
  have h := monotone row
  rw [add,delta] at h
  unfold L at h
  rw [swap] at h
  simpa only [delta] using h

theorem exists_permutation_of_injective {d} (f : Fin d → Fin d) (inj : ∀ i j, f i=f j → i=j) :
    ∃ p : Permutation d, p.f = f := by
  classical
  have onto (j) : ∃ i, f i=j := by
    apply Classical.byContradiction
    intro no
    have nd : (j :: (List.finRange d).map f).Nodup := List.nodup_cons.mpr
      ⟨fun h => by obtain ⟨i,_,eq⟩ := List.mem_map.mp h; exact no ⟨i,eq⟩,
       (List.nodup_finRange d).map _ (fun i k ne eq => ne (inj i k eq))⟩
    have bound := nd.length_le_of_subset (l₂ := List.finRange d) (fun {_} _ => List.mem_finRange _)
    simp at bound
    omega
  let inv j := Classical.choose (onto j)
  have right j : f (inv j)=j := Classical.choose_spec (onto j)
  exact ⟨⟨f,inv,fun i => inj _ _ (right _),right⟩,rfl⟩

/-- A union of m cosets of a multiplicative subgroup has squared
adjacency energy at most m(q-d) on the zero-sum subspace. -/
theorem cosetUnion_coloring_bound {k h m : Nat} (G : SimpleGraph q)
    (s : Fin d → F) (hd : 0 < d) (inj : ∀ i j, s i=s j → i=j)
    (mult : Fin h → F) (hh : 0 < h) (size_eq : d = h*m)
    (nz : ∀ i, mult i ≠ 0) (distinct : ∀ i j, mult i=mult j → i=j)
    (closed : ∀ i j, ∃ l, s l=mult i*s j)
    (edges : ∀ x y, G.adj x y ↔ ∃ i, E.read y=E.read x+s i)
    (color : Colorable G k) : (d:Int)*d ≤ ((k:Int)-1)*((k:Int)-1)*(m*(q-d) : Int) := by
  classical
  have injE {a b : F} (eq : E.idx a=E.idx b) : a=b := by
    simpa only [E.read_idx] using congrArg E.read eq
  have qi (x : Fin q) : E.idx (E.read x)=x := E.idx_read x
  let A (x y : Fin q) : Int := if G.adj x y then 1 else 0
  have row (v : Fin q → Int) (x) :
      act A v x = sumF (fun i => v (E.idx (E.read x+s i))) := by
    let pt (i : Fin d) := E.idx (E.read x+s i)
    have pi {i j} (h : pt i=pt j) : i=j := by
      have he := injE h
      apply inj; grind
    have entry (y) : A x y * v y = sumF (fun i => if y=pt i then v y else 0) := by
      by_cases h : G.adj x y
      · obtain ⟨i,hi⟩ := (edges ..).mp h
        have id : y=pt i := by rw [← qi y,hi]
        have iff (j) : y=pt j ↔ j=i := ⟨fun e => pi (e.symm.trans id),fun e => e ▸ id⟩
        simp only [A,ite_eq_left h,Int.one_mul,iff,delta (f := fun _ => v y)]
      · have none (i) : y ≠ pt i := fun e => h ((edges ..).mpr ⟨i,by rw [e]; exact E.read_idx _⟩)
        simp only [A,ite_eq_right h,Int.zero_mul,ite_eq_right (none _),const,Int.mul_zero]
    simp only [act,entry]; rw [swap]; simp only [delta,pt]
  have size : ((List.finRange d).map (fun i => E.idx (s i))).Nodup := (List.nodup_finRange d).map (fun i => E.idx (s i))
    (fun i j ne eq => ne (inj i j (injE eq)))
  have ple := size.length_le_of_subset (l₂ := List.finRange q) (fun {_} _ => List.mem_finRange _)
  simp only [List.length_map,List.length_finRange] at ple
  apply coloring_energy_bound G (by omega) A (fun _ _ => rfl) d (m*(q-d)) (by omega) (Int.mul_nonneg (by omega) (by omega)) ?_ ?_ color
  · intro x
    simpa [act,Int.mul_one,const] using row (fun _ => 1) x
  intro v center
  let u (x : F) := v (E.idx x)
  let norm := sumF (fun x => v x * v x)
  let power (t : F) := fieldSum E (fun b => sample s u t b * sample s u t b)
  have zero : fieldSum E u = 0 := by simpa only [fieldSum,u,qi] using center
  have total : fieldSum E power = d*(q*norm) := by
    simpa only [power,fieldSum,u,qi,norm] using affine_moment E s inj u zero
  have atZero : power 0 = (d:Int)*d*norm := by
    have line (b : F) : sample s u 0 b = d*u b := by
      simp only [sample,Semiring.zero_mul,AddCommMonoid.add_zero,const]
    have eq (x) : (d:Int)*v x*(d*v x) = ((d:Int)*d)*(v x*v x) := by grind
    simp only [power,fieldSum,line,u,qi,eq,scale,norm]
  let energy := sumF (fun x => act A v x * act A v x)
  have atStep (i) : power (mult i)=energy := by
    let times j := Classical.choose (closed i j)
    have mul (j) : s (times j)=mult i*s j := Classical.choose_spec (closed i j)
    have one := Field.inv_mul_cancel (nz i)
    obtain ⟨p,hp⟩ := exists_permutation_of_injective times (fun j l eq => by
      have h := congrArg s eq
      change s (times j)=s (times l) at h
      simp only [mul] at h
      apply inj; grind)
    have reindex (x : Fin q) : sample s u (mult i) (E.read x) = act A v x := by
      rw [row]
      have shift := Counting.total_permutation p (fun j => u (E.read x+s j))
      simpa only [sample,sumF,hp,mul,u] using shift
    simp only [power,fieldSum,reindex,energy]
  have lower := partial_sum (s := fun i => E.idx (mult i)) (fun _ _ eq => distinct _ _ (injE eq))
    (E.idx 0) (fun i h => nz i (injE h)) (fun t => power (E.read t))
    (fun _ => nonneg (fun _ => sq _))
  simp only [E.read_idx,atZero,atStep,const] at lower
  change _ ≤ fieldSum E power at lower
  rw [total] at lower
  change energy ≤ ((m:Int)*(q-d))*norm
  have sz : (d:Int) = h*m := by simp [size_eq]
  apply Int.le_of_mul_le_mul_left (a := (h:Int)) _ (by omega)
  have rhs : (h:Int)*(m*(q-d)*norm) = d*(q*norm)-d*d*norm := by rw [sz]; grind only
  rw [rhs]
  omega

/-- Single-subgroup specialization. The integer form avoids square roots. -/
theorem subgroup_coloring_bound {k} (G : SimpleGraph q)
    (s : Fin d → F) (hd : 0 < d) (nz : ∀ i, s i ≠ 0)
    (inj : ∀ i j, s i=s j → i=j) (closed : ∀ i j, ∃ l, s l=s i*s j)
    (edges : ∀ x y, G.adj x y ↔ ∃ i, E.read y=E.read x+s i)
    (color : Colorable G k) : (d:Int)*d ≤ ((k:Int)-1)*((k:Int)-1)*(q-d : Int) := by
  simpa using cosetUnion_coloring_bound E G s hd inj s hd (m := 1) (by simp) nz inj
    closed edges color

#print axioms cosetUnion_coloring_bound
#print axioms subgroup_coloring_bound
include E in
/-- A nonzero difference missed by a multiplicatively closed set of d nonzero
field elements forces d⁴ ≤ q(q-d)². The square-complement map plays no role. -/
theorem missing_difference_bound (s : Fin d → F) (hd : 0 < d) (nz : ∀ i, s i ≠ 0)
    (inj : ∀ i j, s i=s j → i=j) (closed : ∀ i j, ∃ l, s l=s i*s j)
    (r : F) (missing : ∀ i j, r ≠ s i-s j) :
    (d:Int)^4 ≤ q*(q-d : Int)^2 := by
  classical
  have injE {a b : F} (eq : E.idx a=E.idx b) : a=b := by
    simpa only [E.read_idx] using congrArg E.read eq
  let X (x : F) : Int := if ∃ i, x=s i then 1 else 0
  have xrow (x : F) : X x = sumF (fun i => if E.idx x = E.idx (s i) then 1 else 0) := by
    by_cases h : ∃ i, x=s i
    · obtain ⟨j,rfl⟩ := h
      have iff (i) : E.idx (s j)=E.idx (s i) ↔ i=j :=
        ⟨fun eq => (inj _ _ (injE eq)).symm,fun eq => eq ▸ rfl⟩
      simp only [X,ite_eq_left (show ∃ i, s j=s i from ⟨j,rfl⟩),iff,delta (f := fun _ => 1)]
    · have no (i) : E.idx x ≠ E.idx (s i) := fun eq => h ⟨i,injE eq⟩
      simp only [X,ite_eq_right h,ite_eq_right (no _),const,Int.mul_zero]
  have mass : fieldSum E X = d := by
    simp only [fieldSum,xrow,E.idx_read]
    rw [swap]
    simp only [delta (f := fun _ => 1),const,Int.mul_one]
  let v (x : F) := (q:Int)*X x + (-(d:Int))
  have center : fieldSum E v = 0 := by
    simp only [fieldSum,v,add,scale,const]
    change _*fieldSum E X+_ = _
    rw [mass]; grind
  have norm : fieldSum E (fun x => v x*v x) = (q:Int)*d*(q-d) := by
    have row (x : F) : v x*v x = ((q:Int)*q-2*q*d)*X x + d*d := by
      unfold v X; split <;> grind
    simp only [fieldSum,row,add,scale,const]
    change _*fieldSum E X+_ = _
    rw [mass]; grind
  let power (t : F) := fieldSum E (fun b => sample s v t b * sample s v t b)
  have total := affine_moment E s inj v center
  change fieldSum E power = _ at total
  rw [norm] at total
  have sq0 : power 0 = (d:Int)*d*(q*d*(q-d)) := by
    have line (b : F) : sample s v 0 b = d*v b := by
      simp only [sample,Semiring.zero_mul,AddCommMonoid.add_zero,const]
    have row (b : F) : (d:Int)*v b*(d*v b) = ((d:Int)*d)*(v b*v b) := by grind
    unfold power
    simp only [line,row,fieldSum,scale]
    rw [← norm]
    rfl
  have rn : r ≠ 0 := by
    intro eq
    let j : Fin d := ⟨0,hd⟩
    exact missing j j (by grind)
  have rinv := Field.inv_mul_cancel rn
  have holes (i j : Fin d) : sample s v (s i) (r*s j) = -((d:Int)*d) := by
    let times l := Classical.choose (closed j l)
    have mul (l) : s (times l)=s j*s l := Classical.choose_spec (closed j l)
    have inv := Field.inv_mul_cancel (nz j)
    obtain ⟨p,hp⟩ := exists_permutation_of_injective times (fun a b eq => by
      have e := congrArg s eq
      change s (times a)=s (times b) at e
      simp only [mul] at e; apply inj; grind)
    have div (l) : s l = s j*s (p.inv l) := by
      have e := mul (p.inv l)
      rwa [← hp,p.right] at e
    have no (l) : ¬ ∃ t, r*s j+s i*s l=s t := by
      rintro ⟨t,eq⟩
      obtain ⟨w,hw⟩ := closed i l
      have h := div t
      have g := div w
      apply missing (p.inv t) (p.inv w)
      grind only
    simp only [sample,v,X,ite_eq_right (no _),Int.mul_zero,Int.zero_add,const]; grind
  have positive (t : F) : 0 ≤ power t := nonneg (fun _ => sq _)
  have low (i) : (d:Int)*((d*d : Int)*(d*d)) ≤ power (s i) := by
    let f (x : Fin q) := sample s v (s i) (E.read x)*sample s v (s i) (E.read x)
    have h := partial_sum (s := fun j => E.idx (r*s j))
      (fun a b eq => by have e := injE eq; apply inj; grind only)
      (E.idx 0) (fun j eq => by have e := injE eq; exact nz j (by grind only))
      f (fun _ => sq _)
    have base : 0 ≤ f (E.idx 0) := sq _
    have val (j) : f (E.idx (r*s j)) = (d*d : Int)*(d*d) := by
      simp only [f,E.read_idx,holes]; grind
    simp only [val,const] at h
    change _ ≤ sumF f
    omega
  have h := partial_sum (s := fun i => E.idx (s i)) (fun _ _ eq => inj _ _ (injE eq))
    (E.idx 0) (fun i eq => nz i (injE eq)) (fun t => power (E.read t)) (fun t => positive _)
  simp only [E.read_idx,sq0] at h
  change _ ≤ fieldSum E power at h
  rw [total] at h
  have bottom := monotone low
  rw [const] at bottom
  have pos : 0 < (d:Int)*d := Int.mul_pos (by omega) (by omega)
  apply Int.le_of_mul_le_mul_left (a := (d:Int)*d) _ pos
  grind only

include E in
/-- Every element is a difference of two subgroup members above the quartic
threshold, with the trivial subgroup excluded. -/
theorem fixedIndex_difference_cover {e : Nat} (s : Fin d → F) (hd : 2 ≤ d)
    (index : q-1 = e*d) (nz : ∀ i, s i ≠ 0) (inj : ∀ i j, s i=s j → i=j)
    (closed : ∀ i j, ∃ l, s l=s i*s j) (large : e^4 < q) (r : F) :
    ∃ i j, r=s i-s j := by
  apply Classical.byContradiction
  intro no
  have h := missing_difference_bound E s (by omega) nz inj closed r (fun i j eq => no ⟨i,j,eq⟩)
  have nd : ((List.finRange d).map (fun i => E.idx (s i))).Nodup :=
    (List.nodup_finRange d).map _ (fun i j ne eq => ne (inj i j
      (by simpa only [E.read_idx] using congrArg E.read eq)))
  have bound := nd.length_le_of_subset (l₂ := List.finRange q) (fun {_} _ => List.mem_finRange _)
  simp at bound
  have nn : 0 ≤ (q:Int)*(q-d) := Int.mul_nonneg (by omega) (by omega)
  have comp : (q:Int)*(q-d) ≤ (q-1)*(q-1) := by
    have h2 := Int.mul_nonneg (a := (q:Int)) (b := (d:Int)-2) (by omega) (by omega)
    grind only
  have ss := Int.mul_le_mul_of_nonneg_right comp nn
  have tt := Int.mul_le_mul_of_nonneg_left comp (sq ((q:Int)-1))
  have upp := Int.le_trans ss tt
  have idx : (q:Int)-1 = e*d := by
    have eq := congrArg Int.ofNat index
    omega
  have main := Int.mul_le_mul_of_nonneg_left h (show (0:Int) ≤ q by omega)
  have fin : (q:Int)*(d:Int)^4 ≤ (e:Int)^4*(d:Int)^4 := by
    rw [idx] at upp; grind only
  have pos : 0 < (d:Int)^4 := Int.pow_pos (by omega : (0:Int) < d)
  have le := Int.le_of_mul_le_mul_right fin pos
  have eq : ((e^4 : Nat) : Int) = (e:Int)^4 := by simp
  omega

/-- Edges containing one scaled subgroup already make every pair near once
the field order exceeds the quartic threshold. Additional edges are allowed. -/
theorem no_squco_above_quartic {e : Nat} (G : SimpleGraph q)
    (s : Fin d → F) (hd : 2 ≤ d) (index : q-1 = e*d)
    (nz : ∀ i, s i ≠ 0) (inj : ∀ i j, s i=s j → i=j)
    (closed : ∀ i j, ∃ l, s l=s i*s j) (large : e^4 < q)
    (c : F) (hc : c ≠ 0) (edges : ∀ x i, G.adj x (E.idx (E.read x+c*s i))) :
    ¬ IsSquco G := by
  apply obstruction_of_full_two_ball G _ (edges (E.idx 0) ⟨0,by omega⟩)
  intro x y
  obtain ⟨i,j,h⟩ := fixedIndex_difference_cover E s hd index nz inj closed large
    (c⁻¹*(E.read y-E.read x))
  have inv := Field.mul_inv_cancel hc
  have eq : E.read x+c*s i = E.read y+c*s j := by grind only
  exact ⟨_,Or.inr (edges x i),Or.inr (eq ▸ edges y j)⟩

#print axioms no_squco_above_quartic
#print axioms missing_difference_bound
#print axioms fixedIndex_difference_cover
end Affine
end SqucoChromatic.DesignSpectrum
