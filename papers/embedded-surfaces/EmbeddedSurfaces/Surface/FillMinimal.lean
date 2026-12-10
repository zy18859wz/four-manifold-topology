import EmbeddedSurfaces.Surface.FillWinding
import EmbeddedSurfaces.Surface.FillNonseparating
import EmbeddedSurfaces.Surface.LabelCompletion
import EmbeddedSurfaces.Geometry.SeedDiskSurgery

/-! Geometric minimality, for the ambient-isotopy classes of unoriented
circles in the actual oriented polynomial seed. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels
namespace Isotopy
variable {S : ClosedOriented 2}
def image (c : C(Circle,S.carrier)) (hc : IsEmbedding c) : CircleImage S := ⟨range c,c,hc,rfl⟩
theorem symmetric {a b : CurveClass S} {n : ℕ} (h : MeetIn S a b n) : MeetIn S b a n := by
  obtain ⟨A,B,ha,hb,hf,hn⟩:=h
  exact ⟨B,A,hb,ha,inter_comm A.val B.val ▸ hf,inter_comm A.val B.val ▸ hn⟩

/-- Moving both representatives by possibly different ambient isotopies
cannot remove a crossing detected by an essential circle-valued map. -/
theorem forced (c d : C(Circle,S.carrier)) (hc : IsEmbedding c) (hd : IsEmbedding d)
    (f : C(S.carrier,Circle)) (fiber : ∀ p, f p= -1 → p∈range c)
    (degree : ¬ (f.comp d).Nullhomotopic) :
    ¬ MeetIn S (curveClass S (image c hc)) (curveClass S (image d hd)) 0 := by
  rintro ⟨A,B,a,b,fin,eqn⟩
  obtain ⟨I,hI0,hI⟩:=(curveClass_eq_iff S _ _).mp a.symm
  obtain ⟨J,hJ0,hJ⟩:=(curveClass_eq_iff S _ _).mp b.symm
  let m (t : unitInterval) (z : Circle) :=
    (I.atTime t).val.symm ((J.atTime t).val (d z))
  have cm : Continuous (fun p : unitInterval × Circle => m p.1 p.2) :=
    I.backward.comp (continuous_fst.prodMk (J.forward.comp (continuous_fst.prodMk (d.continuous.comp continuous_snd))))
  let last : C(Circle,Circle) := ⟨fun z => f (m 1 z), f.continuous.comp (cm.comp (continuous_const.prodMk continuous_id))⟩
  have track : (f.comp d).Homotopy last :=
    { toContinuousMap := ⟨fun p => f (m p.1 p.2), f.continuous.comp cm⟩
      map_zero_left := fun z => by dsimp [m]; rw [hI0,hJ0]; rfl
      map_one_left := fun _ => rfl }
  have miss (z : Circle) : last z≠ -1 := by
    intro hit
    obtain ⟨w,hw⟩:=fiber (m 1 z) hit
    have dis := (Set.ncard_eq_zero fin).mp eqn
    have A' : (J.atTime 1).val (d z) ∈ A.val := by
      rw [←hI]
      exact ⟨c w,⟨w,rfl⟩,(congrArg (I.atTime 1).val hw).trans ((I.atTime 1).val.apply_symm_apply _)⟩
    have B' : (J.atTime 1).val (d z) ∈ B.val := by rw [←hJ]; exact ⟨d z,⟨z,rfl⟩,rfl⟩
    exact (Set.notMem_empty _) (dis ▸ (show (J.atTime 1).val (d z)∈A.val ∩ B.val from ⟨A',B'⟩))
  obtain ⟨z,h⟩:=Degree.misses last miss
  exact degree ⟨z,Homotopic.trans ⟨track⟩ h⟩
end Isotopy

variable {g : ℕ} (o : Orientation 2 (surface g))
local notation "Σ₀" => orientedSurface g o

def label (k : Fin (2*g)) : CurveClass Σ₀ :=
  curveClass Σ₀ (Isotopy.image (S:=Σ₀) (curve k) (embedded k).isEmbedding)

theorem nonseparating_label (k : Fin (2*g)) : Nonseparating Σ₀ (label o k) :=
  ⟨_,rfl,nonseparating k⟩

theorem meet_once {k l : Fin (2*g)} (h : l.val=k.val+1) : MeetOnce Σ₀ (label o k) (label o l) := by
  obtain ⟨p,e⟩:=consecutive_intersection h
  constructor
  · refine ⟨_,_,rfl,rfl,?_,?_⟩
    · change (range (curve k) ∩ range (curve l)).Finite; rw [e]; exact finite_singleton p
    · change (range (curve k) ∩ range (curve l)).ncard=1; rw [e,Set.ncard_singleton]
  · let i : Fin g:=⟨k.val/2,by have:=k.isLt; omega⟩
    let j : Fin g:=⟨l.val/2,by have:=l.isLt; omega⟩
    by_cases par : k.val%2=0
    · have sec : l.val%2≠0 := by omega
      have eqn : i=j := Fin.ext (by dsimp [i,j]; omega)
      have a : curve k=Cycles.holeCycle i := by simp [curve,par,i]
      have b : curve l=(gap i).seam := by rw [eqn]; simp [curve,sec,j]
      intro hz
      have z:=Isotopy.symmetric hz
      apply Isotopy.forced (S:=Σ₀) (curve l) (curve k) (embedded l).isEmbedding (embedded k).isEmbedding (Detector.phase i) _ _ z
      · rw [b]; exact Detector.neg_fiber i
      · rw [a]; exact Detector.essential_a i
    · have sec : l.val%2=0 := by omega
      have eqn : j.val=i.val+1 := by dsimp [i,j]; omega
      have a : curve k=(gap i).seam := by simp [curve,par,i]
      have b : curve l=Cycles.holeCycle j := by simp [curve,sec,j]
      apply Isotopy.forced (S:=Σ₀) (curve k) (curve l) (embedded k).isEmbedding (embedded l).isEmbedding (Detector.phase i)
      · rw [a]; exact Detector.neg_fiber i
      · rw [b]; exact Detector.essential_b i eqn

theorem meet_zero {k l : Fin (2*g)} (h : k.val+1<l.val) : MeetIn Σ₀ (label o k) (label o l) 0 := by
  have e := Set.disjoint_iff_inter_eq_empty.mp (separated h)
  refine ⟨_,_,rfl,rfl,?_,?_⟩
  · change (range (curve k) ∩ range (curve l)).Finite; rw [e]; exact finite_empty
  · change (range (curve k) ∩ range (curve l)).ncard=0; rw [e,Set.ncard_empty]

/-- Distinct labels are genuinely different unoriented ambient-isotopy
classes; their different neighbor sets witness the distinction. -/
theorem distinct (hg : 2≤g) : Injective (label o) := by
  intro k l eqn
  by_contra! ne
  wlog h : k<l generalizing k l
  · exact this eqn.symm ne.symm (lt_of_le_of_ne (le_of_not_gt h) ne.symm)
  by_cases room : l.val+1<2*g
  · let j : Fin (2*g):=⟨l.val+1,room⟩
    have near := (meet_once o (k:=l) (l:=j) rfl).2
    have far := meet_zero o (k:=k) (l:=j) (by change k.val+1<l.val+1; exact Nat.succ_lt_succ h)
    exact near (eqn ▸ far)
  · by_cases floor : 0<k.val
    · let i : Fin (2*g):=⟨k.val-1,by have:=k.isLt; omega⟩
      have near := (meet_once o (k:=i) (l:=k) (by dsimp [i]; omega)).2
      have far := meet_zero o (k:=i) (l:=l) (by change k.val-1+1<l.val; omega)
      exact near (eqn.symm ▸ far)
    · let j : Fin (2*g):=⟨l.val-1,by have:=l.isLt; omega⟩
      have near := (meet_once o (k:=j) (l:=l) (by dsimp [j]; omega)).2
      have far := Isotopy.symmetric (meet_zero o (k:=k) (l:=j) (by change k.val+1<l.val-1; omega))
      exact near (eqn ▸ far)

end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.meet_once
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.distinct
