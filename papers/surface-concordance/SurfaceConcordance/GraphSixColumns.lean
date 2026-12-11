import SurfaceConcordance.GraphSixCover

/-! A product chart over the *entire* connecting annulus in N, including
both halves of the double. The only surface points over a given base point
are the displayed graph values, also at the seams. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def run : C(ℝ,C(Ann,N)) :=
  (⟨fun z : ℝ × Ann => climb z.2 z.1,climb_cont.comp continuous_swap⟩ : C(ℝ × Ann,N)).curry

theorem run_closed : run 0 = run 1 := by
  apply ContinuousMap.ext
  intro a
  change climb a 0 = climb a 1
  norm_num [climb,clip,projIcc]
  exact agree_low _

def runCircle : C(Cycle,C(Ann,N)) :=
  ⟨_,AddCircle.liftIco_zero_continuous run_closed run.continuous.continuousOn⟩

def column : C(Ann × Cycle,N) :=
  ⟨fun z => runCircle z.2 z.1,runCircle.uncurry.continuous.comp continuous_swap⟩

theorem column_eq (a : Ann) (u : Cycle) : column (a,u) = climb a (rep u) := rfl
theorem column_fold (a : Ann) (u : Cycle) : ∃ t, fold (column (a,u)) = attach.L (B a,t) :=
  fold_climb a (rep u)
theorem column_read (a : Ann) (u : Cycle) : vertical (column (a,u)) = u := by
  rw [column_eq,read_climb _ (by constructor <;> linarith [(rep_range u).1,(rep_range u).2])]
  exact AddCircle.coe_equivIco

theorem column_closed : IsClosedEmbedding column := by
  apply column.continuous.isClosedEmbedding
  rintro ⟨a,u⟩ ⟨b,v⟩ e
  obtain ⟨t,h⟩ := column_fold a u
  obtain ⟨r,k⟩ := column_fold b v
  have q := attach.inj_left (h.symm.trans ((congrArg fold e).trans k))
  exact Prod.ext (B_closed.injective (congrArg (fun z : Q => z.1) q))
    ((column_read a u).symm.trans ((congrArg vertical e).trans (column_read b v)))

theorem column_period (a : Ann) {r : ℝ} (hr : r ∈ Ico (0:ℝ) 1) :
    column (a,ang r) = climb a r := by
  rw [column_eq]
  have h : rep (ang r) = r := AddCircle.equivIco_coe_of_mem (by rw [zero_add]; exact hr)
  rw [h]

theorem column_left (a : Ann) (t : I) :
    column (a,ang ((t:ℝ)/2)) = left (B a) t := by
  have h : (t:ℝ)/2 ≤ 1/2 := by linarith [t.property.2]
  rw [column_period a (by constructor <;> linarith [t.property.1]),climb,ite_eq_left h]
  have e : clip (2*((t:ℝ)/2)) = t := by
    rw [show 2*((t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]

theorem column_right (a : Ann) (t : I) : ∃ u, column (a,u) = right (B a) t := by
  rcases t.property.1.eq_or_lt with ht|ht
  · have h : t = 0 := Subtype.ext ht.symm
    rw [h,← agree_low]
    exact ⟨_,column_left a 0⟩
  rcases t.property.2.eq_or_lt with kt|kt
  · have h : t = 1 := Subtype.ext kt
    rw [h,← agree_high]
    exact ⟨_,column_left a 1⟩
  refine ⟨ang (1-(t:ℝ)/2),?_⟩
  rw [column_period a (by constructor <;> linarith),climb,
    ite_eq_right (by linarith : ¬1-(t:ℝ)/2 ≤ 1/2),ite_eq_left (by linarith : 1-(t:ℝ)/2 ≤ 1)]
  have e : clip (2-2*(1-(t:ℝ)/2)) = t := by
    rw [show 2-2*(1-(t:ℝ)/2) = t by ring]
    exact Subtype.ext (clip_eq t.property)
  rw [e]

theorem column_climb (a : Ann) {r : ℝ} (hr : r ∈ Icc (0:ℝ) (3/2)) :
    column (a,ang r) = climb a r := by
  obtain ⟨u,h⟩ : ∃ u, column (a,u) = climb a r := by
    unfold climb
    split_ifs
    · exact ⟨_,column_left a _⟩
    · exact column_right a _
    · exact ⟨_,column_left a _⟩
  have e : u = ang r := (column_read a u).symm.trans
    ((congrArg vertical h).trans (read_climb _ hr))
  exact e ▸ h

variable {d : ℕ}

theorem column_bridge (i : Fin d) (a : Ann) :
    column (a,value d i a.1) = bridge d i a :=
  column_climb a (bridge_range i.isLt _)

theorem bridge_mem (i : Fin d) (a : Ann) : bridge d i a ∈ sheets d :=
  in_chain.mpr ⟨i.val,by omega,.inr ⟨a,rfl⟩⟩

theorem bridge_if_B (hd : 0 < d) (x : ↥(sheets d)) (a : Ann) (e : site d x = B a) :
    ∃ i : Fin d, bridge d i a = x.val := by
  obtain ⟨U,σ,op,mem,fit⟩ := fits_at d (site d x)
  obtain ⟨i,hi⟩ := (fit.local_sheets hd).covers x mem
  by_cases hs : site d x ∈ rest
  · have k := fit.horizontal_eq mem hs hi
    rw [e] at mem hs k
    exact ⟨i,(fit i a hs mem).trans k.symm⟩
  · obtain ⟨b,hb⟩ := bridge_form hs hi
    have h := B_closed.injective ((site_bridge hb).symm.trans e)
    subst b
    exact ⟨i,hb⟩

theorem column_mem (hd : 0 < d) (a : Ann) (u : Cycle) :
    column (a,u) ∈ sheets d ↔ ∃ i : Fin d, u = value d i a.1 := by
  constructor
  · intro h
    let x : ↥(sheets d) := ⟨column (a,u),h⟩
    obtain ⟨t,ht⟩ := column_fold a u
    have eq : folded d x = (B a,t) := attach.inj_left ((folded_eq d x).trans ht)
    obtain ⟨i,hi⟩ := bridge_if_B hd x a (congrArg (fun z : Q => z.1) eq)
    exact ⟨i,(column_read a u).symm.trans
      ((congrArg vertical hi.symm).trans (bridge_read i.isLt a))⟩
  · rintro ⟨i,rfl⟩
    rw [column_bridge]
    exact bridge_mem i a

theorem rest_form (hd : 0 < d) (x : ↥(sheets d)) (h : site d x ∈ rest) :
    ∃ i : Fin d, x.val = includeQ (site d x,times d i) := by
  obtain ⟨U,σ,op,mem,fit⟩ := fits_at d (site d x)
  obtain ⟨i,hi⟩ := (fit.local_sheets hd).covers x mem
  exact ⟨_,fit.horizontal_eq mem h hi⟩

theorem left_mem (hd : 0 < d) {s : Surface} (hs : s ∈ rest) (t : I) :
    left s t ∈ sheets d ↔ ∃ i : Fin d, t = times d i := by
  constructor
  · intro h
    let x : ↥(sheets d) := ⟨left s t,h⟩
    have eq : folded d x = (s,t) := attach.inj_left (folded_eq d x)
    have e : site d x = s := congrArg (fun q : Q => q.1) eq
    obtain ⟨i,hi⟩ := rest_form hd x (e.symm ▸ hs)
    rw [e] at hi
    have k : (s,t) = (s,times d i) := embed_Q.injective hi
    exact ⟨i,congrArg (fun q : Q => q.2) k⟩
  · rintro ⟨i,rfl⟩
    exact horizontal_mem s hs i

end SurfaceConcordance.GraphBuild.Cyclic
