module

public import Brunnian.Branched.Recovery

/-!
# Filling a single boundary component of the full exterior

Both sides are related by an actual surgery on manifolds with boundary.
We apply van Kampen with the puncture and filling maps, tracking a whole
basis through the same whiskers. The map on the exteriors at the end is
the literal inclusion.
-/

@[expose] public section
noncomputable section
namespace Brunnian.Branched
open Set Function CoverGroups Subgroup

variable {ι : Type} {A G : Type} [Group A] [Group G]

theorem quotient_one (c : FreeGroup (Option ι) ≃* A) (p : A →* G)
    (hs : Surjective p) (hk : p.ker = normalClosure {c (FreeGroup.of none)}) :
    ∃ l : FreeGroup ι ≃* G, p (c (FreeGroup.of none)) = 1 ∧
      ∀ t : ι, p (c (FreeGroup.of (some t))) = l (FreeGroup.of t) := by
  have hn : p.ker = killedBasis c {none} := by simp [hk,killedBasis]
  let f := (FreeGroup.freeGroupCongr (someEquiv ι)).trans (survivingBasis c {none} _ hn)
  refine ⟨f.trans (QuotientGroup.quotientKerEquivOfSurjective p hs),
    MonoidHom.mem_ker.mp ?_,fun t => ?_⟩
  · rw [hk]
    exact subset_normalClosure (mem_singleton _)
  · unfold f
    rw [MulEquiv.trans_apply,MulEquiv.trans_apply,FreeGroup.freeGroupCongr_apply,FreeGroup.map.of,
      survivingBasis_of]
    rfl

variable [Finite ι] (F : LinkData (Option ι)) (L : LinkData ι)

theorem filling_diagram (H : Inputs) (hl : ∀ t, L.u t = F.u (some t)) :
    ∃ M : Four, M.pts = drill handle F.Y.pts (F.v ∘ some) ∧
      Surgery M.pts L.X.pts (F.v none) (F.u none) F.p := by
  obtain ⟨M,_,hM,_⟩ := H.surgery.drillIso F.Y (F.surgery.old.reindex (Option.some_injective _))
  have he : L.u = F.u ∘ some := funext hl
  have hL : L.X.pts = drill cap (sphere 4) (F.u ∘ some) := by rw [L.Xpts,he]
  have ht : IsEmb (F.v none) handle (int4 M.pts) :=
    hM.symm ▸ none_emb F.surgery.old H.shapes.handleCpt
  have hb : IsEmb (F.u none) cap (int4 L.X.pts) := hL.symm ▸ none_emb F.tubes H.shapes.capCpt
  refine ⟨M,hM,⟨fun _ => ht,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩,
    ⟨fun _ => hb,fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩,?_,
    fun _ => F.surgery.seamEq none⟩
  rw [drill_single,drill_single,hM,hL,← drill_option,← drill_option]
  exact F.surgery.outside

theorem filling_basis (H : Inputs) (hl : ∀ t, L.u t = F.u (some t))
    (c : FreeGroup (Option ι) ≃* F.X.π) (hc : MeridianBasis F.X F.u c) :
    ∃ (j : Emb F.X L.X) (l : FreeGroup ι ≃* L.X.π),
      j.f = id ∧ Surjective j.π ∧ MeridianBasis L.X L.u l ∧
      j.π (c (FreeGroup.of none)) = 1 ∧
      ∀ t : ι, j.π (c (FreeGroup.of (some t))) = l (FreeGroup.of t) := by
  obtain ⟨M,hM,op⟩ := filling_diagram F L H hl
  obtain ⟨R,k,hR,hk,_⟩ := H.surgery.drillIso M (CircleSurgery.old op)
  have heR : R.pts = drill handle F.Y.pts F.v := by rw [hR,drill_single,hM,← drill_option]
  have he : IsDiff F.p R.pts F.X.pts := by rw [heR]; exact F.outside
  obtain ⟨r,hr,hrp,hpr⟩ := he.inverse_exists
  let u := Emb.ofMap F.X R hr.toIsEmb
  let t := Emb.ofMap R L.X (f := F.p) (by
    rw [hR,drill_single]
    exact op.outside.toIsEmb.restrict Subset.rfl (fun _ hx => (op.outside.maps hx).1))
  have hm : EqOn ((k.comp u).f ∘ F.u none) (F.v none) seam := by
    intro z hz
    have hw : F.v none z ∈ R.pts := heR.symm ▸
      Basis.edge_drill F.surgery.old none (H.shapes.handleFace.symm ▸ hz)
    change k.f (r (F.u none z)) = F.v none z
    rw [hk,← F.surgery.seamEq none z hz,id_eq,hrp hw]
  have hrep : Represents M (F.v none) (k.π (u.π (c (FreeGroup.of none)))) :=
    ((((hc none).map (k.comp u)).congr hm).tubeWord H.standard
      (Basis.into_region op.emb)).represents H.circle
  obtain ⟨hs,hker⟩ := H.surgery.vanKampen op k hR hk t rfl
    (fun _ => u.π (c (FreeGroup.of none))) (fun _ => hrep)
  let e := u.equiv (u.bijective hr)
  have hn : t.π.ker = normalClosure {(c.trans e) (FreeGroup.of none)} := by
    rw [hker,range_const]
    rfl
  obtain ⟨l,h₀,h₁⟩ := quotient_one (c.trans e) t.π hs hn
  have hf : EqOn (t.comp u).f id F.X.pts := hpr
  let j : Emb F.X L.X := ⟨id,(t.comp u).π,(t.comp u).emb.congr hf.symm,
    (t.comp u).induced.congr hf⟩
  refine ⟨j,l,rfl,hs.comp e.surjective,fun a => ?_,h₀,h₁⟩
  rw [← h₁]
  exact ((hc (some a)).map j).congr (fun _ _ => (congrFun (hl a) _).symm)

end Brunnian.Branched
