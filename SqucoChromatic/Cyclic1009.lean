import SqucoChromatic.Core

namespace SqucoChromatic.Cyclic1009
open Base

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

abbrev F := Fin 1009

/-- Bit d is set exactly for the 72 connection differences. -/
private def edge (d : F) := Nat.testBit 2743062034439255967239397385560171600947927860893118233831393099947409499122330968921611897122114251216009720961853262989993721899984412241191489965903162363456794966455239146009321160533684281189615099024206811424357136732769338379490417440220314558650969575786463952339982043134139664500017520816685058 d.val = true
private def closed (d : F) := d=0 ∨ edge d

def graph : SimpleGraph 1009 where
  adj x y := edge (y-x)
  symm := by
    intro x y h
    have neg : ∀ d : F, edge d → edge (-d) := by unfold edge; decide +kernel
    have eq : x-y = -(y-x) := by grind
    exact eq ▸ neg _ h
  loopless x := by have eq : x-x=0 := by grind
                   rw [eq]; unfold edge; decide +kernel

theorem c1009_subgroup_adjacency (x y : F) : graph.adj x y ↔ (y-x).val^72 % 1009 = 1 := by
  have table : ∀ d : F, edge d ↔ d.val^72 % 1009 = 1 := by unfold edge; decide +kernel
  exact table _
#print axioms c1009_subgroup_adjacency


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

theorem c1009_is_squco : IsSquco graph := by
  let p : Permutation 1009 := ⟨(17*·),(831*·),by decide +kernel,by decide +kernel⟩
  apply (squco_iff_dist_ge_three graph).mpr
  refine ⟨p,fun x y => ?_⟩
  rw [near]
  change edge (17*y-17*x) ↔ _
  have lin : ∀ x y : F, 17*y-17*x=17*(y-x) := by grind
  rw [lin]
  have cert : ∀ d : F, edge (17*d) ↔ ¬ball d := by
    unfold edge ball closed edge
    decide +kernel
  exact cert _

private def weight (i : F) : Int :=
  match ((739832302912890109313272603930297491154789607036365109578200434482276857590291990067861516979905819476392814274921623008640602624342927038432008132318785703715456407195003992080352906364948952068724413062163644008034639109777440934625289855890826923169307571196694542178092443793406644598894960940921249086514978676780939697523033544980650072970564124420324310718442933202470833915200668392152967026045300572472504390762812190177844543095005206454800834113841493997246880701287954286979317981378840226468765356222305379297143913423358054050414569708306109565668264693803606726062934665271829007621603194593342595723331645629786970272928079977906176693606028530748952384193713922180957776294095447954985800646388508276286770167707040386572051134986650759986361685513923338579600240086197220629006617685917282088165113300875724662180239211450131614133304550808597397777126100271811290891539909753800899481881757467023482556727906744092408704574879328032435421067688079416488120248295293245730366356597257182243331892083227359021854175048969329985723186613564359272548729475572646110495027135714720748881106044462484588104916372033596231920279187043608045540420935625014693510042942807059363475767883767527424454300126 : Nat) >>> (4*i.val)) % 16 with
  | 0 => -3384
  | 1 => -3093
  | 2 => -2841
  | 3 => -2811
  | 4 => -2455
  | 5 => -2210
  | 6 => -1923
  | 7 => -1756
  | 8 => -479
  | 9 => 135
  | 10 => 308
  | 11 => 312
  | 12 => 1117
  | 13 => 15437
  | _ => 262251

private theorem translated (a : F) (f : F → Int) :
    Counting.total (List.finRange 1009) (fun x => f (x-a)) =
    Counting.total (List.finRange 1009) f := by
  exact Counting.total_permutation ⟨(·-a),(·+a),by grind,by grind⟩ f

private def CorrOK (d : F) := ¬edge d →
    Counting.total (List.finRange 1009) (fun z : F => weight z*weight (z-d)) ≤
      (if d=0 then (89991987489+803222104 : Int) else 0) + (-803222104)

private def Rows : Nat → Prop
  | 0 => True
  | i+1 => (∀ j : Fin 16, CorrOK (Fin.ofNat 1009 (16*i+j.val))) ∧ Rows i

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
private theorem rows18 : Rows 18 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows17⟩
private theorem rows19 : Rows 19 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows18⟩
private theorem rows20 : Rows 20 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows19⟩
private theorem rows21 : Rows 21 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows20⟩
private theorem rows22 : Rows 22 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows21⟩
private theorem rows23 : Rows 23 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows22⟩
private theorem rows24 : Rows 24 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows23⟩
private theorem rows25 : Rows 25 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows24⟩
private theorem rows26 : Rows 26 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows25⟩
private theorem rows27 : Rows 27 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows26⟩
private theorem rows28 : Rows 28 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows27⟩
private theorem rows29 : Rows 29 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows28⟩
private theorem rows30 : Rows 30 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows29⟩
private theorem rows31 : Rows 31 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows30⟩
private theorem rows32 : Rows 32 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows31⟩
private theorem rows33 : Rows 33 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows32⟩
private theorem rows34 : Rows 34 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows33⟩
private theorem rows35 : Rows 35 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows34⟩
private theorem rows36 : Rows 36 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows35⟩
private theorem rows37 : Rows 37 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows36⟩
private theorem rows38 : Rows 38 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows37⟩
private theorem rows39 : Rows 39 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows38⟩
private theorem rows40 : Rows 40 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows39⟩
private theorem rows41 : Rows 41 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows40⟩
private theorem rows42 : Rows 42 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows41⟩
private theorem rows43 : Rows 43 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows42⟩
private theorem rows44 : Rows 44 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows43⟩
private theorem rows45 : Rows 45 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows44⟩
private theorem rows46 : Rows 46 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows45⟩
private theorem rows47 : Rows 47 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows46⟩
private theorem rows48 : Rows 48 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows47⟩
private theorem rows49 : Rows 49 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows48⟩
private theorem rows50 : Rows 50 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows49⟩
private theorem rows51 : Rows 51 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows50⟩
private theorem rows52 : Rows 52 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows51⟩
private theorem rows53 : Rows 53 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows52⟩
private theorem rows54 : Rows 54 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows53⟩
private theorem rows55 : Rows 55 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows54⟩
private theorem rows56 : Rows 56 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows55⟩
private theorem rows57 : Rows 57 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows56⟩
private theorem rows58 : Rows 58 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows57⟩
private theorem rows59 : Rows 59 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows58⟩
private theorem rows60 : Rows 60 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows59⟩
private theorem rows61 : Rows 61 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows60⟩
private theorem rows62 : Rows 62 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows61⟩
private theorem rows63 : Rows 63 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows62⟩
private theorem rows64 : Rows 64 := ⟨by unfold CorrOK Counting.total edge; decide +kernel, rows63⟩
private theorem getRow {m : Nat} (rows : Rows m) {i : Nat} (hi : i<m) (j : Fin 16) :
    CorrOK (Fin.ofNat 1009 (16*i+j.val)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : i=m
    · subst i; exact rows.1 j
    · exact ih rows.2 (by omega)

private theorem corr (d : F) : CorrOK d := by
  have h := getRow rows64 (i := d.val/16) (by omega) (⟨d.val%16,by omega⟩ : Fin 16)
  have eq : Fin.ofNat 1009 (16*(d.val/16)+d.val%16) = d := by
    apply Fin.ext; simp [Fin.ofNat]; omega
  exact eq ▸ h

private def vector (a x : Fin 1009) := weight (x-a)

private theorem gram : ∀ a b, ¬ graph.adj a b → Counting.total (List.finRange 1009) (fun x => vector a x*vector b x) ≤
    (if b=a then (89991987489+803222104 : Int) else 0) + (-803222104) := by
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

theorem c1009_independence_bound (l : List (Fin 1009)) (nd : l.Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ l, ¬graph.adj a b) : l.length ≤ 113 :=
  Counting.gram_independent_bound graph (List.finRange 1009) vector 89991987489 803222104 113
    (by decide) (by decide) gram l nd h

theorem c1009_not_8_colorable : ¬ Colorable graph 8 :=
  Counting.gram_color_obstruction graph (List.finRange 1009) vector 89991987489 803222104 113
    (by decide) (by decide) gram (by decide)

#print axioms c1009_independence_bound

theorem blowups_not_8_colorable (r : Nat) :
    IsSquco (LexIndependent graph r) ∧ ¬ Colorable (LexIndependent graph r) 8 :=
  ⟨lex_independent_squco graph (by decide) c1009_is_squco r,
   fun h => c1009_not_8_colorable ((lex_independent_colorable graph r).mp h)⟩

#print axioms blowups_not_8_colorable

#print axioms c1009_is_squco
#print axioms c1009_not_8_colorable

end SqucoChromatic.Cyclic1009
