theory Comma_Symbolic_Weighted_Sector
  imports Comma_Weighted_Run_Germ.Comma_Weighted_Run_Germ
    Comma_Symbolic_First_Sector_Writer.Comma_Symbolic_Sector_Action
begin

text \<open>The source-issued and weighted sector constructions share a target
on admitted sources. For Near positions, their elapsed literal weights also
agree. Entry duration and the full round remain separate obligations.\<close>

lemma comma_symbolic_weighted_sector_target:
  assumes admitted: "comma_round_admitted source"
  shows "germ_target (comma_sector_weighted_germ r source) =
    comma_decisive_sector_target r source"
proof -
  have projection: "germ_target (comma_sector_weighted_germ r source) =
      snd (comma_sector_control r source)"
    by (simp add: comma_sector_weighted_germ_def comma_sector_control_def
      split: prod.splits)
  show ?thesis
    using comma_decisive_sector_target_refines_fast[OF admitted, of r]
      comma_fast_sector_target_correct[of r source]
      comma_fast_sector_refines[OF admitted, of r] projection by simp
qed

lemma comma_symbolic_weighted_near_duration:
  assumes admitted: "comma_round_admitted (Comma_Near f delta h)"
    and exponent: "5 \<le> p"
  shows "comma_symbolic_sector_duration p (Comma_Near f delta h) =
    comma_weight_evaluate p
      (germ_weight (comma_sector_weighted_germ r (Comma_Near f delta h)))"
proof -
  have bounds: "1 \<le> f" "f \<le> 9" "1 \<le> h" "h \<le> 540"
    using admitted by simp_all
  have germ: "comma_near_closed_germ f h = comma_near_germ f h"
    by (rule comma_near_closed_germ_correct[OF bounds])
  show ?thesis
    by (simp add: comma_sector_weighted_germ_def comma_sector_germ_def
      comma_weight_evaluate_def germ split: prod.splits)
qed

ML \<open>
  val checked = @{thms comma_symbolic_weighted_sector_target
    comma_symbolic_weighted_near_duration};
  val _ = Comma_Proof_Dependency_Audit.require_native_clean @{context}
    "Symbolic weighted sector bridge" checked;
\<close>
end
