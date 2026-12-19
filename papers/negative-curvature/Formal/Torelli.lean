module

public import Formal.Classes

@[expose] public section
noncomputable section
namespace Niu

/-- A cover-independent interface. All actions below will be constructed,
and agreement with change of basepoint is expressed by BaseChange. -/
structure Action (G M : Type) [Group G] [TopologicalSpace M] where
  hom : (M ≃ₜ M) →* Outer G
  null : ∀ {f}, (asMap 1).Homotopic (asMap f) → hom f = 1

variable {G M X : Type} [Group G] [TopologicalSpace M] [TopologicalSpace X]

def Deck.act (d : Deck G M X) : Action G M := ⟨d.outer, d.outer_null⟩

/-- Compare with the induced map on π₁ along every return path to q. -/
def BaseChange (q : M) (a : Action (FundamentalGroup M q) M) : Prop :=
  ∀ f : M ≃ₜ M, ∀ r : Path (f q) q,
    ∃ σ : MulAut (FundamentalGroup M q), a.hom f = QuotientGroup.mk' (inner _) σ ∧
      ∀ b, σ b = FundamentalGroup.fundamentalGroupMulEquivOfPath r
        (FundamentalGroup.map (asMap f) q b)

theorem base_unique [PathConnectedSpace M] (q : M)
    {a b : Action (FundamentalGroup M q) M} (ha : BaseChange q a) (hb : BaseChange q b) :
    a = b := by
  have he : a.hom = b.hom := by
    ext f
    let r := PathConnectedSpace.somePath (f q) q
    obtain ⟨σ, es, hs⟩ := ha f r
    obtain ⟨τ, et, ht⟩ := hb f r
    have eq : σ = τ := MulEquiv.ext fun x => (hs x).trans (ht x).symm
    rw [es,et,eq]
  cases a
  cases b
  congr

variable (o : Orientation M) (a : Action G M)

def topAction : TopMCG o →* Outer G :=
  QuotientGroup.lift (topPaths o).component (a.hom.comp (positive o).subtype) (by
    rintro f ⟨u,hu₀,hu₁,hc⟩
    apply MonoidHom.mem_ker.mpr
    apply a.null
    exact ⟨⟨⟨fun z => (u z.1).val z.2,hc.1⟩,fun x => by change (u 0).val x = x; rw [hu₀]; rfl,
      fun x => by change (u 1).val x = f.val x; rw [hu₁]⟩⟩)

abbrev T := ↥(topAction o a).ker

variable [ChartedSpace Euc4 M]

def smAction : SmoothMCG o →* Outer G := (topAction o a).comp (forgetMCG o)
abbrev S := ↥(smAction o a).ker

def u : S o a →* T o a := ((forgetMCG o).comp (smAction o a).ker.subtype).codRestrict
    (topAction o a).ker (fun x => x.property)

end Niu
