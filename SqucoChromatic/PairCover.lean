import SqucoChromatic.Core

namespace SqucoChromatic
open Base

/-- Every distinct pair becomes an edge in at least one coordinate. -/
def PairCover {n} (G : SimpleGraph n) (maps : List (Fin n → Fin n)) : Prop :=
  ∀ x y, x ≠ y → ∃ f ∈ maps, G.adj (f x) (f y)

private def boxes (alphabet : ι → List α) : List ι → List (List α)
  | [] => [[]]
  | i :: tail => (alphabet i).flatMap fun a => (boxes alphabet tail).map (a :: ·)

private theorem volume (alphabet : ι → List α) (coords : List ι) :
    (boxes alphabet coords).length = (coords.map (fun i => (alphabet i).length)).prod := by
  induction coords with
  | nil => rfl
  | cons i tail ih => simp [boxes,List.length_flatMap,ih,List.map_const']

private theorem uniqueWords {alphabet : ι → List α}
    (nd : ∀ i, (alphabet i).Nodup) (coords : List ι) : (boxes alphabet coords).Nodup := by
  induction coords with
  | nil => simp [boxes]
  | cons i tail ih =>
    apply List.pairwise_flatMap.mpr
    refine ⟨fun a _ => ih.map _ (fun _ _ ne eq => ne (List.cons.inj eq).2), ?_⟩
    apply (nd i).imp
    intro a b ne u hu v hv eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact ne (List.cons.inj eq).1

private theorem enlarge {A B : ι → List α} (h : ∀ i, A i ⊆ B i) (l : List ι) :
    boxes A l ⊆ boxes B l := by
  induction l with
  | nil => exact fun _ hx => hx
  | cons i l ih =>
    intro w hw
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact List.mem_flatMap.mpr ⟨a,h i ha,List.mem_map.mpr ⟨t,ih ht,rfl⟩⟩

private theorem overlap {A B : ι → List α} (l : List ι) {w : List α}
    (ha : w ∈ boxes A l) (hb : w ∈ boxes B l) : ∀ i ∈ l, ∃ a, a ∈ A i ∧ a ∈ B i := by
  induction l generalizing w with
  | nil => simp
  | cons j l ih =>
    obtain ⟨a,aa,wa⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,bb,wb⟩ := List.mem_flatMap.mp hb
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp wa
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp wb
    cases eq
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨a,aa,bb⟩
    · exact ih ht hu i hi

private theorem prod_lower (l : List ι) (s : ι → Nat) (b : Nat) (h : ∀ i, b ≤ s i) :
    b ^ l.length ≤ (l.map s).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simpa [Nat.pow_succ,Nat.mul_comm] using Nat.mul_le_mul (h i) ih

private theorem flat_lower (l : List ι) (s : ι → List α) (b : Nat)
    (h : ∀ i, b ≤ (s i).length) : l.length * b ≤ (l.flatMap s).length := by
  induction l with
  | nil => simp
  | cons i l ih => simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (h i) ih

/-- Disjoint products of closed neighborhoods, one product per vertex. -/
theorem pairCover_volume {n d} (G : SimpleGraph n) (hs : IsSquco G)
    (maps : List (Fin n → Fin n)) (cover : PairCover G maps)
    (mindeg : ∀ x, d ≤ degree G x) : n * (d+1)^maps.length ≤ n^maps.length := by
  classical
  obtain ⟨p,far⟩ := (squco_iff_dist_ge_three G).mp hs
  let ball (x : Fin n) := x :: neighbors G x
  have mem {x a} : a ∈ ball x ↔ Step G x a := by simp [ball,neighbors,Step,List.mem_finRange,eq_comm]
  have nd (x) : (ball x).Nodup := by
    simp only [ball,List.nodup_cons]
    exact ⟨by simp [neighbors,G.loopless], (List.nodup_finRange n).filter _⟩
  let A (x : Fin n) (f : Fin n → Fin n) := ball (p.inv (f x))
  let words x := boxes (A x) maps
  let vs := List.finRange n
  have disj : (vs.flatMap words).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun x _ => uniqueWords (fun _ => nd _) maps, ?_⟩
    apply (List.nodup_finRange n).imp
    intro x y ne u hu v hv eq
    obtain ⟨f,hf,edge⟩ := cover x y ne
    obtain ⟨a,ax,ay⟩ := overlap maps hu (eq ▸ hv) f hf
    exact ((far (p.inv (f x)) (p.inv (f y))).mp (by simpa only [p.right] using edge))
      ⟨a,mem.mp ax,mem.mp ay⟩
  have upper := disj.length_le_of_subset (l₂ := boxes (fun _ => vs) maps) (by
    intro w hw
    obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp hw
    exact enlarge (A := A x) (fun _ {_} _ => List.mem_finRange _) maps hx)
  have lower := flat_lower vs words ((d+1)^maps.length) (fun x => by
    unfold words
    rw [volume]
    exact prod_lower _ _ _ (fun f => Nat.succ_le_succ (mindeg (p.inv (f x)))))
  exact Nat.le_trans (by simpa [vs] using lower) (by simpa [volume,vs,List.map_const'] using upper)

/-- A fixed density and a fixed number of covering maps bound the order. -/
theorem pairCover_order {n d r} (G : SimpleGraph n) (hs : IsSquco G)
    (maps : List (Fin n → Fin n)) (cover : PairCover G maps)
    (mindeg : ∀ x, d ≤ degree G x) (density : n ≤ r*(d+1)) : n ≤ r^maps.length := by
  have h := Nat.le_trans (pairCover_volume G hs maps cover mindeg)
    (Nat.pow_le_pow_left density maps.length)
  rw [Nat.mul_pow] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by omega))

/-- Regular graphs covered by k permuted copies have bounded order when squco.
The covering permutations need not preserve adjacency. -/
theorem regular_pairCover_order {n d} (G : SimpleGraph n) (hs : IsSquco G)
    (ps : List (Permutation n)) (cover : PairCover G (ps.map Permutation.f))
    (reg : ∀ x, degree G x = d) : n ≤ ps.length ^ ps.length := by
  classical
  by_cases empty : n = 0
  · omega
  by_cases hp : ps = []
  · subst ps
    simp only [List.length_nil,Nat.pow_zero]
    apply Classical.byContradiction
    intro h
    obtain ⟨_,bad,_⟩ := cover ⟨0,by omega⟩ ⟨1,by omega⟩ (fun e => Nat.zero_ne_one (congrArg Fin.val e))
    simp at bad
  let o : Fin n := ⟨0,by omega⟩
  let row (p : Permutation n) := (neighbors G (p.f o)).map p.inv
  have hlen (p) : (row p).length = d := by simpa [row,degree] using reg (p.f o)
  have sub : List.finRange n ⊆ o :: ps.flatMap row := by
    intro y _
    by_cases eq : o = y
    · simp [eq]
    obtain ⟨f,hf,edge⟩ := cover o y eq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr
      ⟨p.f y, by simpa [neighbors,List.mem_finRange] using edge,p.left y⟩⟩
  have hlen' := (List.nodup_finRange n).length_le_of_subset sub
  simp [List.length_flatMap,hlen,List.map_const'] at hlen'
  have pos : 0 < ps.length := List.length_pos_iff.mpr hp
  have density : n ≤ ps.length * (d+1) := by rw [Nat.mul_succ]; omega
  simpa using pairCover_order G hs _ cover (fun x => Nat.le_of_eq (reg x).symm) density

#print axioms pairCover_volume
#print axioms regular_pairCover_order

private theorem degree_transport {n} (G : SimpleGraph n) (p : Permutation n) {x y}
    (h : ∀ z, G.adj x z ↔ G.adj y (p.f z)) : degree G x = degree G y := by
  classical
  have mem (a b) : b ∈ neighbors G a ↔ G.adj a b := by simp [neighbors,List.mem_finRange]
  have nd (a) : (neighbors G a).Nodup := (List.nodup_finRange n).filter _
  have mapped : ((neighbors G x).map p.f).Nodup := (nd x).map p.f (fun a b ne eq => ne (by simpa only [p.left] using congrArg p.inv eq))
  have eq := List.perm_ext_iff_of_nodup mapped (nd y)
  have perm := eq.mpr (fun z => by
    constructor
    · intro hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact (mem ..).mpr ((h a).mp ((mem ..).mp ha))
    · intro hz
      exact List.mem_map.mpr ⟨p.inv z,(mem ..).mpr ((h _).mpr
        (by simpa only [p.right] using (mem ..).mp hz)),p.right z⟩)
  simpa only [degree,List.length_map] using perm.length_eq

section Field
open Lean.Grind
variable {F : Type} [Field F] {q : Nat} (encode : F → Fin q) (decode : Fin q → F)
    (de : ∀ a, decode (encode a) = a) (ed : ∀ x, encode (decode x) = x)

private def relabel (f g : F → F) (gf : ∀ a, g (f a) = a) (fg : ∀ a, f (g a) = a) :
    Permutation q where
  f x := encode (f (decode x))
  inv x := encode (g (decode x))
  left x := by simp only [de,gf,ed]
  right x := by simp only [de,fg,ed]

include encode de ed in
/-- A connection set containing bH suffices. The representatives cover the
nonzero field by rH. No hypothesis on the square-complement isomorphism. -/
theorem field_coset_order (G : SimpleGraph q) (hs : IsSquco G) (S H : F → Prop)
    (edges : ∀ x y, G.adj x y ↔ S (decode y - decode x))
    (b : F) (hb : b ≠ 0) (inside : ∀ h, H h → S (b*h))
    (reps : List F) (units : ∀ r ∈ reps, r ≠ 0)
    (cosets : ∀ t : F, t ≠ 0 → ∃ r ∈ reps, ∃ h, H h ∧ t = r*h) :
    q ≤ reps.length ^ reps.length := by
  classical
  let scalar (a : F) (nz : a ≠ 0) := relabel encode decode de ed
    (a * ·) (a⁻¹ * ·) (fun x => by rw [← Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul])
    (fun x => by rw [← Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.one_mul])
  let move (r : F) : Permutation q := if nz : r ≠ 0 then
    scalar (b*r⁻¹) (by
      have h := Field.mul_inv_cancel nz
      intro z
      have := congrArg (· * r) z
      grind) else scalar b hb
  have regular (x : Fin q) : degree G x = degree G (encode 0) := by
    let p := relabel encode decode de ed (fun z => z-decode x) (fun z => z+decode x)
      (fun _ => by grind) (fun _ => by grind)
    exact degree_transport G p (fun z => by simp only [edges,p,relabel,de,show ∀ a : F, a - 0 = a from fun a => by grind])
  apply Nat.le_trans (regular_pairCover_order G hs (reps.map move) ?_ regular) (by simp)
  intro x y ne
  have diff : decode y - decode x ≠ 0 := by
    intro h
    have eq : decode x = decode y := by grind
    exact ne (by simpa only [ed] using congrArg encode eq)
  obtain ⟨r,hr,h,hh,eq⟩ := cosets _ diff
  refine ⟨(move r).f,List.mem_map.mpr ⟨move r,List.mem_map.mpr ⟨r,hr,rfl⟩,rfl⟩,?_⟩
  apply (edges ..).mpr
  simp only [move,dite_eq_left (units r hr),scalar,relabel,de]
  have inv := Field.inv_mul_cancel (units r hr)
  have pal : b * r⁻¹ * decode y - b * r⁻¹ * decode x = b*h := calc
    _ = (b * r⁻¹) * (decode y - decode x) := by grind
    _ = b*h := by rw [eq]; grind
  exact pal ▸ inside h hh

#print axioms field_coset_order
end Field
end SqucoChromatic
