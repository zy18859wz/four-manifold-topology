module

public import Brunnian.Finite.Proper
public import Brunnian.Partner.Openness

/-!
# Covering degree, choice of sheet, and the closed case of Definition 4.2
-/

@[expose] public section
noncomputable section
namespace Brunnian
open Function Set Branched CoverGroups

variable {X M T : Four} {d : ℕ} {χ : M.π →* CyclicGroup d} {y : M.π}

namespace Cover

theorem degree_of_index (p : Cover T M) (hd : 0 < d) (e : p.π.range.index = d) :
    p.Degree d := by
  obtain ⟨P,hP,c,hc⟩ := p.induced
  have h : P = ⟨p.maps.restrict p.f T.pts M.pts,p.cover.continuous⟩ :=
    ContinuousMap.ext (fun x => Subtype.ext (hP x))
  subst P
  let a : C(T.pts,M.pts) := ⟨p.maps.restrict p.f T.pts M.pts,p.cover.continuous⟩
  rw [realizes_index (FundamentalGroup.map a T.base) c.conj p.π hc,
    pointed_index a p.cover T.base] at e
  have n := (Nat.card_congr (SmoothCoverOn.toFiber p.maps (a T.base))).trans e
  have s := SmoothCoverOn.of_one_fiber p.maps p.localDiff p.cover M.isConnected.isPreconnected
    hd (a T.base).property n
  exact fun x => s.degree _ x.property

theorem degree_of_character (p : Cover T M) (hd : 2 ≤ d)
    (hχ : χ y = Multiplicative.ofAdd 1) (hp : p.π.range = χ.ker) : p.Degree d := by
  let : NeZero d := ⟨by omega⟩
  exact p.degree_of_index (by omega) (hp.symm ▸ character_index hχ)

theorem closed (p : Cover T M) (hp : p.FinitelySheeted) (hm : M.Closed) :
    T.Closed := by
  refine ⟨p.compact hp hm.1,eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)⟩
  exact hx.2 ((p.localDiff.inside_iff hx.1).mp
    ((show int4 M.pts = M.pts from Body.int_eq_of_closed hm).ge (p.maps hx.1)))

/-- The two basings can differ by an arbitrary element downstairs. -/
theorem lifted_power_conjugate (p : Cover T M) (hd : 2 ≤ d)
    (hχ : χ y = Multiplicative.ofAdd 1) (hp : p.π.range = χ.ker)
    {x z : T.π} (hx : p.π x = y ^ d) (hz : IsConj (y ^ d) (p.π z)) : IsConj x z := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨g,hg⟩ := isConj_iff.mp hz
  obtain ⟨u,hu⟩ := conjugate_power hχ g
  have hr : u.val ∈ p.π.range := hp.symm ▸ u.property
  obtain ⟨w,hw⟩ := hr
  have hi := (indexTheorem (SmoothCoverOn.of_cover p (p.degree_of_character hd hχ hp)) p.induced).1
  refine isConj_iff.mpr ⟨w,hi ?_⟩
  rw [map_mul,map_mul,map_inv,hw,hx,hu,hg]

end Cover

theorem CanOperate.conj {x z : T.π} (h : CanOperate T x) (k : IsConj x z) :
    CanOperate T z := by
  obtain ⟨w,rfl⟩ := isConj_iff.mp k
  obtain ⟨X,u,v,p,hr,hs,hf⟩ := h
  exact ⟨X,u,v,p,hr.conj w,hs,hf⟩

theorem FitsJ.closed_iff (h : M.Closed) : FitsJ M ↔ ∃ s, IsJ s M := by
  refine ⟨?_,fun ⟨_,hh⟩ => ⟨_,M,hh,Emb.id M,fun _ _ e => e⟩⟩
  rintro ⟨s,J,hJ,i,_⟩
  exact ⟨s,h,hJ.2.post (Diffeomorphic.symm ⟨_,i.diff_of_closed h⟩)⟩

/-- On a closed base the result of a successful operation is itself J_s. -/
theorem detects_closed_iff (C : ClosedSurgery) (h : M.Closed) (v : HOne M) :
    Detects M v d ↔ 2 ≤ d ∧ ∃ (y : M.π) (χ : M.π →* CyclicGroup d),
      BasisElement y ∧ Signed v (Group.Abelianization.of y) ∧ χ y = Multiplicative.ofAdd 1 ∧
      ∃ (T : Four) (p : Cover T M), p.Degree d ∧ p.π.range = χ.ker ∧
      ∃ (x : T.π) (Y : Four) (u r g : V → V) (s : ℕ), p.π x = y ^ d ∧
        Represents T u x ∧ Surgery T.pts Y.pts u r g ∧ IsJ s Y := by
  constructor
  · rintro ⟨hd,y,χ,b,hv,hχ,T,p,hp,x,hx,Y,u,r,g,hr,hs,hf⟩
    have k := p.degree_of_character hd hχ hp
    obtain ⟨s,hJ⟩ := (FitsJ.closed_iff (C hs (p.closed ⟨d,k⟩ h))).mp hf
    exact ⟨hd,y,χ,b,hv,hχ,T,p,k,hp,x,Y,u,r,g,s,hx,hr,hs,hJ⟩
  · rintro ⟨hd,y,χ,b,hv,hχ,T,p,_,hp,x,Y,u,r,g,s,hx,hr,hs,hJ⟩
    exact ⟨hd,y,χ,b,hv,hχ,T,p,hp,x,hx,Y,u,r,g,hr,hs,(FitsJ.closed_iff hJ.1).mpr ⟨s,hJ⟩⟩

end Brunnian
