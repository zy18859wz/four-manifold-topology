import ArcMarkedHomeomorphism
import EmbeddedSurfaces.Geometry.SeedOddSeamOrder

/-! The same change of coordinates connects the core complement and gives
a signed homology detector on the uncut surface by van Kampen. -/
noncomputable section
open Set Function Topology ContinuousMap OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
namespace EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
open RimIncidence RoofStep Seed ProductMarking Labels HeightBall
variable {S : ClosedOriented 2} {A : Site S} {r : ℕ}
  {a : Path (bank A false) (bank A true)} (M : PolygonHomeomorphism A a r)

theorem connected_of_compact (E : ↥(compactCut A) ≃ₕ Page (2*r+1)) : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ := by
  letI : PathConnectedSpace Square := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0:Plane) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one))
  letI : PathConnectedSpace (Page (2*r+1)):=inferInstance
  have join (x : compactCut A) : Joined (E.invFun (E x)) x := ⟨E.left_inv.some.evalAt x⟩
  letI : PathConnectedSpace (compactCut A) :=
    { nonempty := ⟨bank A false⟩
      joined := fun x y => (join x).symm.trans (((PathConnectedSpace.joined (E x) (E y)).map E.invFun.continuous).trans (join y)) }
  let body:=compactCut A
  let X := (range (AnnularCut.core A.cylinder))ᶜ
  have sub : body⊆X := by
    rintro z hz ⟨t,e⟩
    exact hz ⟨(t,0),⟨mem_univ _,by constructor <;> linarith [A.cutoff.hd]⟩,e⟩
  let base:=bank A false
  have reach {y : S.carrier} (hy : y∈body) : JoinedIn X base.val y :=
    ((isPathConnected_iff_pathConnectedSpace.mpr ‹PathConnectedSpace (compactCut A)›).joinedIn _ base.property y hy).mono sub
  refine ⟨base.val,sub base.property,?_⟩
  intro y hy
  by_cases hb : y∈body
  · exact reach hb
  · have hi : y∈A.cylinder '' (univ ×ˢ Ioo (-(A.cutoff.d+1)) (A.cutoff.d+1)) := not_not.mp hb
    obtain ⟨⟨z,h⟩,_,rfl⟩:=hi
    have nz : h≠0 := fun e=>hy ⟨z,congrArg (fun x : ℝ=>A.cylinder (z,x)) e.symm⟩
    let k:=ArcMarkedBanks.height A.cutoff.d (decide (0<h))
    have toBank : A.cylinder (z,k)∈body := by
      rintro ⟨p,hp,e⟩
      have eqn : p.2=k:=congrArg Prod.snd (A.cylinder_open.injective e)
      have b:=hp.2
      rw [eqn] at b
      by_cases ph : 0<h <;> simp [k,ph,ArcMarkedBanks.height] at b <;> linarith
    refine (reach toBank).trans ⟨((Path.refl z).prod (Path.segment k h)).map A.cylinder.continuous,?_⟩
    intro t; rintro ⟨v,e⟩
    have eqn : (0:ℝ)=Path.segment k h t:=congrArg Prod.snd (A.cylinder_open.injective e)
    have here : Path.segment k h t∈segment ℝ k h:=Path.range_segment k h ▸ mem_range_self t
    rcases lt_or_gt_of_ne nz with n|n
    · have hk : k<0 := by simp [k,ArcMarkedBanks.height,n.not_gt];linarith [A.cutoff.hd]
      exact ((convex_Iio (0:ℝ)).segment_subset hk n here).ne eqn.symm
    · have hk : 0<k := by simp [k,ArcMarkedBanks.height,n];linarith [A.cutoff.hd]
      exact ((convex_Ioi (0:ℝ)).segment_subset hk n here).ne eqn

include M in
theorem PolygonHomeomorphism.connected : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ :=
  connected_of_compact M.map.toHomotopyEquiv

variable {conn : IsPathConnected (range (AnnularCut.core A.cylinder))ᶜ} {p : Span A conn}
  (N : Comparison A conn p r)
local notation "P" => A.nativeCover conn
local notation "wide" => AnnularCut.thick_connected A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le conn
local notation "angular" => AnnularCut.angular A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide

def Comparison.cutCharacter := (OddSeamOrder.character r).comp N.pageEquiv.toMonoidHom

theorem Comparison.cutCharacter_bank (b : Bool) : N.cutCharacter (bankElement A conn b)=.ofAdd 1 := by
  have h:=N.raw_marked
  obtain ⟨m,e⟩:=OddSeamOrder.signed_values r
  cases b with
  | false => exact (congrArg (OddSeamOrder.character r) h.1).trans e
  | true =>
    have inv : OddSeamOrder.character r (SeamLongitudes.main (2*r+1) (by omega))=.ofAdd 1 := by
      rw [map_inv] at m
      exact inv_injective m
    have eqn:=(congrArg (OddSeamOrder.character r) h.2).trans inv
    change N.cutCharacter (_ * bankElement A conn true * _⁻¹)=_ at eqn
    rw [map_mul,map_mul,map_inv,mul_comm (N.cutCharacter (bankChange A conn p)),mul_assoc,mul_inv_cancel, mul_one] at eqn
    exact eqn

include N in
theorem Comparison.character_exists :
    ∃ χ : Loops S.carrier A.nativeBank →* Zc,χ.comp ((P).fromV ())=(angular).toMonoidHom := by
  have c : (P).Compatible N.cutCharacter (fun _=>(angular).toMonoidHom) (fun _ _=>1) := by
    refine ⟨fun _=>rfl,?_⟩
    rintro ⟨⟩ b x
    let f := ((MulEquiv.ofBijective ((P).right () b) (AnnularCut.bank_isomorphisms A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide b)).trans (angular))
    let b₁:=ArcMarkedBanks.bankTurn A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide b
    have one : f b₁=.ofAdd 1 := ArcMarkedBanks.winding_on_bank A.cylinder A.cylinder_open A.cutoff.d A.cutoff.hd.le wide b
    let n:=(f x).toAdd
    have power : x=b₁^n := by
      apply f.injective
      rw [map_zpow,one]; change n=n*1; simp
    rw [power,map_zpow,map_zpow,map_zpow,map_zpow]
    change N.cutCharacter (bankElement A conn b)^n=1*((f b₁)^n)*1⁻¹
    rw [N.cutCharacter_bank,one,one_mul,inv_one,mul_one]
  obtain ⟨χ,prop,_⟩:=(P).mapping c
  exact ⟨χ,prop.2.1 ()⟩

include N in
theorem Comparison.essential : Injective (onLoops (AnnularCut.core A.cylinder) 1) := by
  obtain ⟨χ,mark⟩:=N.character_exists
  let j:=A.cylinder
  let v:=A.cylinder_open.isEmbedding.toHomeomorph
  let hz : C(Circle,Rim.Annulus):=(ContinuousMap.id _).prodMk (.const _ 0)
  let k:=(v:C(Rim.Annulus,range j)).comp hz
  have back (x : Loops Circle 1) : (angular) (onLoops k 1 x)=winding 1 x := by
    change winding 1 (onLoops ContinuousMap.fst _ ((loopEquiv v.toHomotopyEquiv (1,0)).symm (onLoops k 1 x)))=_
    rw [show onLoops k 1 x=(loopEquiv v.toHomotopyEquiv (1,0)) (onLoops hz 1 x) from onLoops_comp ..,MulEquiv.symm_apply_apply]
    change winding 1 (onLoops ContinuousMap.fst (hz 1) (onLoops hz 1 x))=_
    rw [←onLoops_comp]
    congr 1
    obtain ⟨⟨x⟩⟩:=x
    induction x using Path.Homotopic.Quotient.ind with | mk x=>rfl
  intro x y e
  apply (winding 1).injective
  rw [←back x,←back y]
  change (angular).toMonoidHom _=(angular).toMonoidHom _
  rw [←mark]
  apply congrArg χ
  let δ := (P).connectingPath () false
  have front (x : Loops Circle 1) : (P).fromV () (onLoops k 1 x)=rebase (_root_.Quotient.out δ) (onLoops (AnnularCut.core j) 1 x) := by
    change mapBasedLoops (into (range j)) δ (onLoops k 1 x)=_
    rw [show δ=Path.Homotopic.Quotient.mk (_root_.Quotient.out δ) from (_root_.Quotient.out_eq δ).symm,←rebase_mapBased,←onLoops_comp]
    rw [show (Path.Homotopic.Quotient.mk (_root_.Quotient.out δ):Arrow _ _)=δ from _root_.Quotient.out_eq _]
    rfl
  exact (front x).trans ((congrArg (rebase (_root_.Quotient.out δ)) e).trans (front y).symm)

/-- Geometric change of coordinates alone now supplies connectedness,
essentiality, the two signed peripheral words and the chosen stable letter. -/
def PolygonHomeomorphism.marking (hr : r≠0) : IntrinsicCut A :=
  M.intrinsic M.connected hr (M.comparison M.connected).essential

theorem PolygonHomeomorphism.crossing (hr : r≠0) :
    (M.marking hr).cut.crossing=(circuit A M.connected (openSpan A M.connected a))⁻¹ :=
  M.stable M.connected hr (M.comparison M.connected).essential

end EmbeddedSurfaces.Geometry.Rim.History.ArcMarked
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.connected
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.character_exists
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.Comparison.essential
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.marking
#print axioms EmbeddedSurfaces.Geometry.Rim.History.ArcMarked.PolygonHomeomorphism.crossing
