theory Comma_Symbolic_Source_Live_Cycle_Candidate
  imports Comma_Symbolic_Source_Point_Trace.Comma_Symbolic_Source_Point_Trace
begin

text \<open>This is an untrusted candidate found by inspecting physical-writer
proposals. The arithmetic checks below do not certify any source action,
edge, closed set, or infinite continuation. Source point traces must be
proved independently for each listed entry.\<close>

type_synonym comma_point_cycle_proposal = "(comma_boundary_state \<times> nat \<times> nat) list"

definition comma_source_live_cycle_candidate :: comma_point_cycle_proposal where
  "comma_source_live_cycle_candidate = [
    ((Comma_N,2,10),2,7), ((Comma_N,7,12),1,2), ((Comma_Z,2,13),1,9),
    ((Comma_Z,9,14),1,7), ((Comma_Z,7,15),1,6), ((Comma_N,6,16),2,9),
    ((Comma_N,9,18),1,2), ((Comma_Z,2,19),4,6), ((Comma_Z,6,23),2,6),
    ((Comma_Z,6,25),2,2), ((Comma_N,2,27),0,8), ((Comma_Z,8,27),16,2),
    ((Comma_Z,2,43),3,8), ((Comma_N,8,46),2,4), ((Comma_N,4,48),5,3),
    ((Comma_N,3,53),2,3), ((Comma_N,3,55),0,5), ((Comma_Z,5,55),3,6),
    ((Comma_Z,6,58),0,8), ((Comma_N,8,58),4,6), ((Comma_N,6,62),1,7),
    ((Comma_Z,7,63),3,9), ((Comma_N,9,66),2,2), ((Comma_Z,2,68),1,3),
    ((Comma_Z,3,69),4,2), ((Comma_Z,2,73),4,3), ((Comma_Z,3,77),1,7),
    ((Comma_Z,7,78),1,3), ((Comma_Z,3,79),3,4), ((Comma_N,4,82),4,3),
    ((Comma_N,3,86),1,4), ((Comma_N,4,87),3,3), ((Comma_N,3,90),5,5),
    ((Comma_Z,5,95),1,7), ((Comma_Z,7,96),1,2), ((Comma_N,2,97),3,9),
    ((Comma_N,9,100),2,2), ((Comma_Z,2,102),0,6), ((Comma_N,6,102),2,4),
    ((Comma_N,4,104),7,3), ((Comma_Z,3,111),3,2), ((Comma_N,2,114),10,3),
    ((Comma_N,3,124),0,5), ((Comma_N,5,124),3,3), ((Comma_N,3,127),0,5),
    ((Comma_Z,5,127),1,7), ((Comma_Z,7,128),6,8), ((Comma_N,8,134),9,9),
    ((Comma_Z,9,143),2,3), ((Comma_N,3,145),0,5), ((Comma_Z,5,145),1,4),
    ((Comma_N,4,146),7,3), ((Comma_N,3,153),1,9), ((Comma_N,9,154),1,4),
    ((Comma_Z,4,155),1,8), ((Comma_N,8,156),3,7), ((Comma_N,7,159),1,9),
    ((Comma_N,9,160),2,4), ((Comma_N,4,162),1,4), ((Comma_Z,4,163),6,4),
    ((Comma_Z,4,169),1,3), ((Comma_Z,3,170),8,3), ((Comma_N,3,178),0,5),
    ((Comma_N,5,178),5,7), ((Comma_Z,7,183),2,7), ((Comma_N,7,185),3,7),
    ((Comma_Z,7,188),2,6), ((Comma_Z,6,190),0,8), ((Comma_N,8,190),1,6),
    ((Comma_N,6,191),1,4), ((Comma_N,4,192),4,8), ((Comma_Z,8,196),2,2),
    ((Comma_Z,2,198),0,6), ((Comma_N,6,198),1,6), ((Comma_N,6,199),1,6),
    ((Comma_Z,6,200),1,4), ((Comma_Z,4,201),1,8), ((Comma_Z,8,202),4,4),
    ((Comma_N,4,206),3,7), ((Comma_N,7,209),3,3), ((Comma_N,3,212),1,5),
    ((Comma_Z,5,213),2,3), ((Comma_Z,3,215),5,7), ((Comma_Z,7,220),2,2),
    ((Comma_Z,2,222),0,6), ((Comma_Z,6,222),1,7), ((Comma_Z,7,223),3,4),
    ((Comma_Z,4,226),1,3), ((Comma_Z,3,227),1,5), ((Comma_N,5,228),4,8),
    ((Comma_N,8,232),5,5), ((Comma_Z,5,237),1,6), ((Comma_N,6,238),1,5),
    ((Comma_Z,5,239),1,5), ((Comma_Z,5,240),0,9), ((Comma_Z,9,240),6,8),
    ((Comma_N,8,246),1,6), ((Comma_N,6,247),4,3), ((Comma_Z,3,251),1,7),
    ((Comma_Z,7,252),6,3), ((Comma_Z,3,258),6,7), ((Comma_Z,7,264),4,6),
    ((Comma_Z,6,268),1,5), ((Comma_N,5,269),0,9), ((Comma_N,9,269),1,3),
    ((Comma_Z,3,270),3,4), ((Comma_N,4,273),3,9), ((Comma_Z,9,276),1,9),
    ((Comma_Z,9,277),3,7), ((Comma_Z,7,280),2,2), ((Comma_Z,2,282),0,6),
    ((Comma_Z,6,282),2,2), ((Comma_Z,2,284),8,4), ((Comma_N,4,292),2,9),
    ((Comma_N,9,294),12,4), ((Comma_N,4,306),1,7), ((Comma_N,7,307),3,8),
    ((Comma_N,8,310),1,6), ((Comma_Z,6,311),4,3), ((Comma_Z,3,315),1,8),
    ((Comma_N,8,316),5,9), ((Comma_N,9,321),2,7), ((Comma_N,7,323),5,8),
    ((Comma_N,8,328),1,9), ((Comma_N,9,329),1,4), ((Comma_N,4,330),5,7),
    ((Comma_N,7,335),2,8), ((Comma_N,8,337),1,8), ((Comma_Z,8,338),1,7),
    ((Comma_N,7,339),6,2), ((Comma_Z,2,345),1,3), ((Comma_Z,3,346),6,9),
    ((Comma_Z,9,352),4,5), ((Comma_Z,5,356),1,2), ((Comma_Z,2,357),1,2),
    ((Comma_N,2,358),1,4), ((Comma_Z,4,359),8,3), ((Comma_Z,3,367),10,6),
    ((Comma_Z,6,377),4,3), ((Comma_Z,3,381),1,8), ((Comma_Z,8,382),3,8),
    ((Comma_N,8,385),2,4), ((Comma_Z,4,387),12,7), ((Comma_N,7,399),7,8),
    ((Comma_Z,8,406),1,6), ((Comma_Z,6,407),2,9), ((Comma_Z,9,409),3,8),
    ((Comma_N,8,412),4,7), ((Comma_Z,7,416),1,2), ((Comma_Z,2,417),3,4),
    ((Comma_Z,4,420),1,3), ((Comma_Z,3,421),6,2), ((Comma_Z,2,427),2,4),
    ((Comma_Z,4,429),1,3), ((Comma_Z,3,430),8,8), ((Comma_N,8,438),2,6),
    ((Comma_Z,6,440),0,8), ((Comma_Z,8,440),4,3), ((Comma_N,3,444),6,5),
    ((Comma_Z,5,450),6,4), ((Comma_N,4,456),16,3), ((Comma_N,3,472),0,5),
    ((Comma_Z,5,472),4,3), ((Comma_Z,3,476),3,3), ((Comma_N,3,479),3,6),
    ((Comma_N,6,482),1,6), ((Comma_Z,6,483),4,4), ((Comma_Z,4,487),1,3),
    ((Comma_N,3,488),7,7), ((Comma_N,7,495),1,8), ((Comma_N,8,496),1,5),
    ((Comma_Z,5,497),2,4), ((Comma_N,4,499),4,4), ((Comma_Z,4,503),7,7),
    ((Comma_Z,7,510),2,6), ((Comma_N,6,512),1,9), ((Comma_N,9,513),5,4),
    ((Comma_Z,4,518),8,9), ((Comma_N,9,526),5,6), ((Comma_N,6,531),5,8),
    ((Comma_Z,8,536),1,7), ((Comma_Z,7,537),11,3), ((Comma_Z,3,548),1,2),
    ((Comma_Z,2,549),1,9), ((Comma_N,9,550),1,4), ((Comma_N,4,551),1,5),
    ((Comma_N,5,552),3,3), ((Comma_Z,3,555),3,5), ((Comma_Z,5,558),1,8),
    ((Comma_Z,8,559),17,2), ((Comma_Z,2,576),0,6), ((Comma_Z,6,576),9,7),
    ((Comma_N,7,585),1,6), ((Comma_N,6,586),8,9), ((Comma_N,9,594),2,2),
    ((Comma_Z,2,596),1,7), ((Comma_Z,7,597),3,4), ((Comma_N,4,600),5,5),
    ((Comma_Z,5,605),2,4), ((Comma_Z,4,607),4,2), ((Comma_Z,2,611),3,5),
    ((Comma_N,5,614),4,4), ((Comma_Z,4,618),1,3), ((Comma_Z,3,619),2,4),
    ((Comma_N,4,621),2,5), ((Comma_N,5,623),1,8), ((Comma_Z,8,624),4,9),
    ((Comma_N,9,628),6,6), ((Comma_N,6,634),1,5), ((Comma_Z,5,635),1,5),
    ((Comma_N,5,636),1,3), ((Comma_N,3,637),0,5), ((Comma_N,5,637),10,6),
    ((Comma_Z,6,647),0,9), ((Comma_Z,9,647),9,6), ((Comma_N,6,656),1,7),
    ((Comma_Z,7,657),3,5), ((Comma_N,5,660),2,8), ((Comma_Z,8,662),6,9),
    ((Comma_Z,9,668),5,9), ((Comma_N,9,673),1,5), ((Comma_Z,5,674),0,9),
    ((Comma_Z,9,674),1,7), ((Comma_Z,7,675),1,6), ((Comma_N,6,676),3,3),
    ((Comma_N,3,679),0,5), ((Comma_Z,5,679),3,8), ((Comma_N,8,682),7,5),
    ((Comma_N,5,689),0,9), ((Comma_Z,9,689),5,8), ((Comma_N,8,694),4,7),
    ((Comma_Z,7,698),4,4), ((Comma_Z,4,702),3,9), ((Comma_N,9,705),4,9),
    ((Comma_N,9,709),1,3), ((Comma_N,3,710),4,2), ((Comma_Z,2,714),0,6),
    ((Comma_Z,6,714),2,2), ((Comma_N,2,716),2,9), ((Comma_N,9,718),2,8),
    ((Comma_N,8,720),2,8), ((Comma_N,8,722),1,6), ((Comma_Z,6,723),1,9),
    ((Comma_Z,9,724),2,3), ((Comma_Z,3,726),2,8), ((Comma_Z,8,728),4,2),
    ((Comma_Z,2,732),0,6), ((Comma_N,6,732),3,6), ((Comma_Z,6,735),0,9),
    ((Comma_Z,9,735),6,6), ((Comma_Z,6,741),10,8), ((Comma_N,8,751),1,5),
    ((Comma_N,5,752),0,8), ((Comma_N,8,752),1,2), ((Comma_Z,2,753),1,2),
    ((Comma_N,2,754),1,4), ((Comma_N,4,755),1,3), ((Comma_N,3,756),4,7),
    ((Comma_Z,7,760),2,3), ((Comma_N,3,762),4,2), ((Comma_Z,2,766),1,9),
    ((Comma_Z,9,767),2,6), ((Comma_Z,6,769),0,8), ((Comma_N,8,769),1,3),
    ((Comma_N,3,770),6,9), ((Comma_N,9,776),4,9), ((Comma_N,9,780),1,7),
    ((Comma_Z,7,781),4,6), ((Comma_Z,6,785),1,4), ((Comma_Z,4,786),1,8),
    ((Comma_Z,8,787),19,6), ((Comma_Z,6,806),9,6), ((Comma_Z,6,815),4,4),
    ((Comma_Z,4,819),1,6), ((Comma_N,6,820),6,4), ((Comma_Z,4,826),1,7),
    ((Comma_N,7,827),4,6), ((Comma_Z,6,831),1,6), ((Comma_N,6,832),1,5),
    ((Comma_Z,5,833),1,5), ((Comma_N,5,834),1,3), ((Comma_N,3,835),0,5),
    ((Comma_N,5,835),9,3), ((Comma_N,3,844),0,5), ((Comma_Z,5,844),8,4),
    ((Comma_Z,4,852),1,8), ((Comma_Z,8,853),3,4), ((Comma_N,4,856),6,6),
    ((Comma_N,6,862),3,9), ((Comma_Z,9,865),4,2), ((Comma_N,2,869),3,3),
    ((Comma_N,3,872),1,5), ((Comma_N,5,873),1,4), ((Comma_Z,4,874),3,8),
    ((Comma_Z,8,877),3,3), ((Comma_Z,3,880),2,8), ((Comma_Z,8,882),2,5),
    ((Comma_N,5,884),0,8), ((Comma_Z,8,884),5,7), ((Comma_N,7,889),3,3),
    ((Comma_Z,3,892),2,2), ((Comma_Z,2,894),0,6), ((Comma_Z,6,894),3,9),
    ((Comma_N,9,897),1,4), ((Comma_Z,4,898),4,3), ((Comma_Z,3,902),2,9),
    ((Comma_Z,9,904),4,5), ((Comma_Z,5,908),1,7), ((Comma_Z,7,909),5,5),
    ((Comma_N,5,914),1,9), ((Comma_Z,9,915),2,9), ((Comma_N,9,917),7,8),
    ((Comma_Z,8,0),1,8), ((Comma_Z,8,1),9,2)]"

definition comma_point_cycle_step ::
    "(comma_boundary_state \<times> nat \<times> nat) \<Rightarrow> (comma_boundary_state \<times> nat \<times> nat) \<Rightarrow> bool" where
  "comma_point_cycle_step row following \<longleftrightarrow>
    (let (q,crossings,digit) = row; (next,_,_) = following in
      comma_source_point_trace (snd (snd q)) (comma_finite_initial q) crossings (Comma_Terminal_Fork digit) \<and>
      comma_boundary_valid q \<and> comma_boundary_valid next \<and>
      (fst next = Comma_N \<or> fst next = Comma_Z) \<and>
      fst (snd next) = digit \<and> snd (snd next) = (snd (snd q)+crossings) mod 924)"

definition comma_point_cycle_trace_obligations :: "comma_point_cycle_proposal \<Rightarrow> bool" where
  "comma_point_cycle_trace_obligations rows \<longleftrightarrow> rows \<noteq> [] \<and>
    list_all (\<lambda>(row,following). comma_point_cycle_step row following)
      (zip rows (tl rows @ [hd rows]))"

lemma comma_point_cycle_pairs_nil:
  "list_all (\<lambda>(row,following). comma_point_cycle_step row following) []"
  by simp

lemma comma_point_cycle_pairs_cons:
  assumes "comma_point_cycle_step row following"
    and "list_all (\<lambda>(row,following). comma_point_cycle_step row following) rest"
  shows "list_all (\<lambda>(row,following). comma_point_cycle_step row following) ((row,following)#rest)"
  using assms by simp

lemma comma_point_cycle_obligations_from_pairs:
  assumes "rows \<noteq> []" "pairs = zip rows (tl rows @ [hd rows])"
    "list_all (\<lambda>(row,following). comma_point_cycle_step row following) pairs"
  shows "comma_point_cycle_trace_obligations rows"
  using assms by (simp add: comma_point_cycle_trace_obligations_def)

lemma comma_source_live_cycle_candidate_shape:
  "length comma_source_live_cycle_candidate = 314"
  "hd comma_source_live_cycle_candidate = ((Comma_N,2,10),2,7)"
  "sum_list (map (\<lambda>(_,crossings,_). crossings) comma_source_live_cycle_candidate) = 924"
  by (simp_all add: comma_source_live_cycle_candidate_def)

ML \<open>
  val checked = @{thms comma_source_live_cycle_candidate_shape comma_point_cycle_pairs_nil
    comma_point_cycle_pairs_cons comma_point_cycle_obligations_from_pairs};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Untrusted source cycle proposal shape"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
