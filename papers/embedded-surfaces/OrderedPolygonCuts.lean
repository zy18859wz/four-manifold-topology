import PositionedCutSequence

/-! Prepare the compact marks in the given chronological order. The last
cut is prepared using its preceding dual. It creates no additional label. -/
noncomputable section
open Function Set OAI.AlgebraicTopology.VanKampen
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.Geometry.Rim.History
open Labels
variable {S : ClosedOriented 2}

private theorem meet_comm {a b : CurveClass S} {n : ℕ} (h : MeetIn S a b n) : MeetIn S b a n := by
  obtain ⟨u,v,hu,hv,fin,num⟩:=h
  exact ⟨v,u,hv,hu,inter_comm u.val v.val ▸ fin,inter_comm u.val v.val ▸ num⟩

private def adjacent {n : ℕ} (size : 2≤n) (i : Fin n) : Fin n :=
  if hi : i.val+1<n then ⟨i.val+1,hi⟩ else ⟨i.val-1,by omega⟩

attribute [local irreducible] CompactPage.successor Site.scale Site.coreCurve ParamCurve.cls

theorem prepare_in_order {n : ℕ} (len : 2≤n) (A : Fin n→Site S) (q : S.carrier)
    (outside : ∀ i,q∉AnnularCut.removed (A i).cylinder (A i).cutoff.d)
    (ns : ∀ i, Nonseparating S (A i).coreCurve.cls)
    (chain : (List.ofFn fun i=>(A i).coreCurve.cls).IsChain (MeetOnce S))
    (r : ℕ) (hr : r≠0) (classify : RelativeSurfaceClassification S r) :
    ∃ (width : Fin n→ℝ) (hw : ∀ i,0<width i),
      let B:=fun i=>(A i).scale (width i) (hw i)
      ∃ C : ∀ i,CompactPage (B i),
        (∀ i,q∉AnnularCut.removed (B i).cylinder (B i).cutoff.d ∧ (C i).genus=r) ∧
        (List.finRange n).IsChain (fun i j=>(C i).successor (B j)) := by
  have adj (k : ℕ) (hk : k+1<n) : MeetOnce S (A ⟨k,by omega⟩).coreCurve.cls (A ⟨k+1,hk⟩).coreCurve.cls := by
    have step:=List.isChain_iff_getElem.mp chain k (by simpa using hk)
    rw [List.getElem_ofFn,List.getElem_ofFn] at step
    exact step
  have dual (i : Fin n) : MeetOnce S (A i).coreCurve.cls (A (adjacent len i)).coreCurve.cls := by
    by_cases hi : i.val+1<n
    · simpa [adjacent,hi] using adj i.val hi
    · have hz : i.val-1+1=i.val:=by omega
      have b:=adj (i.val-1) (by omega)
      have h : (⟨i.val-1+1,by omega⟩:Fin n)=i:=Fin.ext hz
      rw [h] at b
      rw [adjacent,dif_neg hi]
      exact ⟨meet_comm b.1,fun contrary=>b.2 (meet_comm contrary)⟩
  obtain ⟨w,hw,C,ok⟩:=prepare_cuts A q outside (adjacent len) ns dual r hr classify
  refine ⟨w,hw,C,fun i=>⟨(ok i).1,(ok i).2.1⟩,List.isChain_iff_getElem.mpr ?_⟩
  intro k hk
  have lim : k+1<n:=by simpa using hk
  let i : Fin n:=⟨k,by omega⟩
  let j : Fin n:=⟨k+1,lim⟩
  have a : (List.finRange n)[k]=i := Fin.ext (by simp [i])
  have b : (List.finRange n)[k+1]=j := Fin.ext (by simp [j])
  have edge : adjacent len i=j := by unfold adjacent; rw [dif_pos lim]
  rw [a,b,←edge]
  exact (ok i).2.2

end EmbeddedSurfaces.Geometry.Rim.History
#print axioms EmbeddedSurfaces.Geometry.Rim.History.prepare_in_order
