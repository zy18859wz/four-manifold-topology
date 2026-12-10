import EmbeddedSurfaces.Surface.FillGraphStraighten
import EmbeddedSurfaces.Surface.FillOrdered
import EmbeddedSurfaces.Topology.RimIncidence

/-! The graph straightening theorem with all intersection and marking
hypotheses discharged on the ordered polynomial chain. -/
noncomputable section
open Set Function Topology ContinuousMap
namespace EmbeddedSurfaces.Geometry.Seed.FillChain
open Labels Labels.MarkedCircle
namespace Graph
variable {g : ℕ}
private def angle := RimIncidence.angleEquiv
private theorem angle_zero : angle 0 = 1 := by
  simp [angle,RimIncidence.angleEquiv,AddCircle.homeomorphCircle_apply]
private theorem angle_half : angle half = -1 := by
  change RimIncidence.angleEquiv (((1/2:ℝ)):C₁)= -1
  rw [RimIncidence.angleEquiv,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  apply Subtype.ext
  simp [Circle.coe_exp]
  convert Complex.exp_pi_mul_I using 2 <;> ring

private def coord (k : Fin (2*g)) : C₁≃ₜCircle :=
  if k.val%2=0 then angle else angle.trans (Homeomorph.neg Circle)

def edge (k : Fin (2*g)) : C(C₁,surface g) := (curve k).comp (coord k : C(C₁,Circle))

theorem edge_range (k : Fin (2*g)) : range (edge k)=range (curve k) :=
  (coord k).surjective.range_comp _

private theorem gap_at_left (i : Fin g) : (gap i).seam (-1)=Cycles.holeCycle i 1 := by
  apply Subtype.ext
  change (Span.pointAt (gap i) (-1))=(center i+(Cycles.vector 1).1,(Cycles.vector 1).2,0)
  simp [Span.pointAt,Span.abscissa,gap_lo,Cycles.vector]

private theorem based (i : Fin g) (a b : Fin (2*g)) (ha : a.val=2*i.val) (hb : b.val=2*i.val+1) : edge a 0=edge b 0 := by
  have ai : a.val/2=i.val := by omega
  have bi : b.val/2=i.val := by omega
  have ap : a.val%2=0 := by omega
  have bp : b.val%2≠0 := by omega
  change curve a (coord a 0)=curve b (coord b 0)
  simp only [coord,ap,bp,ite_true,ite_false,Homeomorph.trans_apply,angle_zero,curve,ai,bi]
  exact (gap_at_left i).symm

private theorem parity {i j : Fin (2*g)} (diff : i≠j) {z w : Circle} (hit : curve i z=curve j w) :
    i.val%2≠j.val%2 := by
  intro e
  have ni : i.val≠j.val := fun h => diff (Fin.ext h)
  have sep : Disjoint (range (curve i)) (range (curve j)) := by
    rcases lt_or_gt_of_ne ni with h|h
    · apply separated; omega
    · exact (separated (k:=j) (l:=i) (by omega)).symm
  exact disjoint_left.mp sep (mem_range_self z) ⟨w,hit.symm⟩

private theorem real_param {i j : Fin (2*g)} (diff : i≠j) {z w : Circle} (hit : curve i z=curve j w) :
    (z:ℂ).im=0 := by
  have par:=parity diff hit
  let a : Fin g:=⟨i.val/2,by have:=i.isLt; omega⟩
  let b : Fin g:=⟨j.val/2,by have:=j.isLt; omega⟩
  by_cases ip : i.val%2=0
  · have jp : j.val%2≠0 := by omega
    have y:=congrArg (fun p : surface g => p.val.2.1) hit
    simpa [curve,ip,jp,Cycles.holeCycle,Cycles.vector,Span.seam,Span.pointAt] using y
  · have jp : j.val%2=0 := by omega
    have h:=congrArg (fun p : surface g => p.val.2.2) hit
    simp only [curve,ip,jp,ite_true,ite_false] at h
    change (gap a).width*Real.sqrt ((gap a).factor ((gap a).abscissa (z:ℂ).re))*(z:ℂ).im=0 at h
    have pos := Real.sqrt_pos.mpr ((gap a).positive _ ((gap a).abscissa_mem (Span.re_bound z)))
    exact (mul_eq_zero.mp h).resolve_left (mul_pos (gap a).width_pos pos).ne'

private theorem real_two (z : Circle) (im : (z:ℂ).im=0) : z=1 ∨ z= -1 := by
  have sq:=Cycles.vector_sq z
  change (z:ℂ).re^2+(z:ℂ).im^2=1 at sq; rw [im] at sq
  have zero : ((z:ℂ).re-1)*((z:ℂ).re+1)=0 := by nlinarith
  rcases mul_eq_zero.mp zero with d|d
  · exact Or.inl (Subtype.ext (Complex.ext (by change (z:ℂ).re=1; linarith) im))
  · exact Or.inr (Subtype.ext (Complex.ext (by change (z:ℂ).re= -1; linarith) im))

private theorem angles {i j : Fin (2*g)} (diff : i≠j) {z w} (hit : edge i z=edge j w) :
    z=0 ∨ z=half := by
  have h:=real_param (z:=coord i z) (w:=coord j w) diff hit
  have ca : ((angle z:Circle):ℂ).im=0 := by
    unfold coord at h; split at h
    · exact h
    · simpa using h
  rcases real_two (angle z) ca with a|a
  · exact Or.inl (angle.injective (a.trans angle_zero.symm))
  · exact Or.inr (angle.injective (a.trans angle_half.symm))

private theorem unique' {i j : Fin (2*g)} (less : i<j) {z w z' w'} (hit : edge i z=edge j w) (hit' : edge i z'=edge j w') :
    edge i z=edge i z' := by
  by_cases near : j.val=i.val+1
  · obtain ⟨p,hp⟩:=consecutive_intersection near
    have atCross {v u} (h : edge i v=edge j u) : edge i v=p := by
      have mem : edge i v ∈ range (curve i) ∩ range (curve j) := ⟨mem_range_self _,⟨_,h.symm⟩⟩
      rwa [hp,mem_singleton_iff] at mem
    exact (atCross hit).trans (atCross hit').symm
  · have le : i.val<j.val:=less
    exact False.elim (disjoint_left.mp (separated (k:=i) (l:=j) (by omega)) (mem_range_self (coord i z)) ⟨_,hit.symm⟩)

theorem marking (g : ℕ) : MarkedGraph.Marking (edge (g:=g)) where
  embedded k := (embedded k).isEmbedding.comp (coord k).isEmbedding
  anchors := by intro i j diff z w h; exact angles diff h
  unique := by
    intro i j d z w z' w' e b
    rcases lt_or_gt_of_ne d with h|h
    · exact unique' h e b
    · exact e.trans ((unique' h e.symm b.symm).trans b.symm)
  based := by
    intro k
    let i : Fin g:=⟨k.val/2,by have:=k.isLt; omega⟩
    by_cases even : k.val%2=0
    · let j : Fin (2*g):=⟨k.val+1,by have:=k.isLt; omega⟩
      exact ⟨j,fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega,0,
        based i k j (by dsimp [i]; omega) (by dsimp [j,i]; omega)⟩
    · let j : Fin (2*g):=⟨k.val-1,by have:=k.isLt; omega⟩
      exact ⟨j,fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega,0,
        (based i j k (by dsimp [j,i]; omega) (by dsimp [i]; omega)).symm⟩

/-- Every homeomorphism literally preserving each chain curve straightens
on the entire embedded graph to one of finitely many simultaneous sign choices. -/
theorem straighten (f : surface g≃ₜsurface g) (keep : ∀ i, f '' range (curve i)=range (curve i)) :
    ∃ (sign : Fin (2*g)→Bool) (A : Family (⊤ : Subgroup (MarkedGraph.support (edge (g:=g)) ≃ₜ MarkedGraph.support edge))),
      (∀ i z, ((A.atTime 0).val (MarkedGraph.point edge i z)).val=f (edge i z)) ∧
      (∀ i z, (A.atTime 1).val (MarkedGraph.point edge i z)=MarkedGraph.point edge i (direction (sign i) z)) ∧
      (∀ t {i j : Fin (2*g)}, i≠j → ∀ {z w}, edge i z=edge j w →
        (A.atTime t).val (MarkedGraph.point edge i z)=MarkedGraph.point edge i z) :=
  MarkedGraph.straighten (marking g) f (fun i => by simpa only [edge_range] using keep i)
end Graph
end EmbeddedSurfaces.Geometry.Seed.FillChain
#print axioms EmbeddedSurfaces.Geometry.Seed.FillChain.Graph.straighten
