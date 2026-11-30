theory Comma_Normalized_Marker
  imports Comma_Normalized_Source_Round.Comma_Normalized_Source_Round
    Comma_Decade_Entry_Seam.Comma_Decade_Entry_Seam
    Comma_Symbolic_Crossing_Parent.Comma_Symbolic_Crossing_Parent
begin

datatype comma_round_marker =
    Comma_Marker_Entry nat nat
  | Comma_Marker_Boundary bool nat nat

definition comma_marker_seam :: "nat \<Rightarrow> bool" where
  "comma_marker_seam x \<longleftrightarrow> x \<le> 90 \<and> x < 10*((x+9) mod 10)+1"

definition comma_marker_carrier :: "comma_round_marker set" where
  "comma_marker_carrier =
    (\<lambda>(x,r). Comma_Marker_Entry x r) `
      ({x. comma_marker_seam x} \<times> {..<924}) \<union>
    (\<lambda>(north,a,r). Comma_Marker_Boundary north a r) `
      (UNIV \<times> {2..9} \<times> {..<924})"

lemma comma_marker_carrier_finite: "finite comma_marker_carrier"
proof -
  have "finite {x. comma_marker_seam x}"
    by (rule finite_subset[of _ "{..90}"]) (auto simp: comma_marker_seam_def)
  then show ?thesis by (simp add: comma_marker_carrier_def)
qed

lemma comma_marker_boundary_member:
  assumes "2 \<le> a" "a \<le> 9" "phase < 924"
  shows "Comma_Marker_Boundary north a phase \<in> comma_marker_carrier"
  unfolding comma_marker_carrier_def
  by (rule UnI2, rule image_eqI[where x="(north,a,phase)"]) (use assms in simp_all)

fun comma_marker_phase :: "comma_round_marker \<Rightarrow> nat" where
  "comma_marker_phase (Comma_Marker_Entry x r) = r"
| "comma_marker_phase (Comma_Marker_Boundary north a r) = r"

fun comma_marker_source :: "comma_round_marker \<Rightarrow> comma_finite_position" where
  "comma_marker_source (Comma_Marker_Entry x r) = Comma_Entry 1 0 x"
| "comma_marker_source (Comma_Marker_Boundary north a r) =
    (if north then Comma_Near (a-1) 0 1 else Comma_Entry a 0 0)"

lemma comma_marker_source_admitted:
  assumes "marker \<in> comma_marker_carrier"
  shows "comma_round_admitted (comma_marker_source marker)"
    "comma_round_delta (comma_marker_source marker) = 0"
    "comma_marker_phase marker < 924"
  using assms by (cases marker; auto simp: comma_marker_carrier_def comma_marker_seam_def split: if_splits)+

fun comma_marker_outgoing :: "nat \<Rightarrow> comma_round_result \<Rightarrow> comma_round_marker list" where
  "comma_marker_outgoing phase (Comma_Round_Cross child) =
    (case child of Comma_Entry f d x \<Rightarrow> [Comma_Marker_Entry x ((phase+1) mod 924)] | _ \<Rightarrow> [])"
| "comma_marker_outgoing phase (Comma_Round_Fork a d) =
    [Comma_Marker_Boundary True a phase, Comma_Marker_Boundary False a phase]"
| "comma_marker_outgoing phase (Comma_Round_Landmine d) = []"
| "comma_marker_outgoing phase Comma_Round_Invalid = []"

theorem comma_marker_actual_round_closed:
  assumes member: "marker \<in> comma_marker_carrier"
    and exponent: "5 \<le> p" and phase: "p mod 924 = comma_marker_phase marker"
    and receipt: "comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,terminal,outcome)"
  shows "outcome \<noteq> Comma_Round_Invalid \<and>
    set (comma_marker_outgoing (comma_marker_phase marker) outcome) \<subseteq> comma_marker_carrier"
proof -
  note admitted = comma_marker_source_admitted[OF member]
  have control: "comma_decisive_endpoint_round (comma_marker_phase marker) (comma_marker_source marker) = outcome"
    using comma_symbolic_round_receipt_control[of p "comma_marker_source marker"] receipt phase by simp
  have normalized: "(case outcome of
      Comma_Round_Cross child \<Rightarrow> (\<exists>x\<le>90. child = Comma_Entry 1 1 x)
    | Comma_Round_Fork a d \<Rightarrow> d=0 \<and> 2\<le>a \<and> a\<le>9
    | Comma_Round_Landmine d \<Rightarrow> d=0 | Comma_Round_Invalid \<Rightarrow> False)"
    using comma_decisive_round_normalized[OF admitted(1,2), of "comma_marker_phase marker"] control by simp
  show ?thesis
  proof (cases outcome)
    case (Comma_Round_Cross child)
    obtain x where x: "x \<le> 90" "child = Comma_Entry 1 1 x" using normalized Comma_Round_Cross by auto
    have terminal: "terminal = child"
      by (rule comma_point_cross_receipt_terminal[OF admitted(1) exponent]) (use receipt Comma_Round_Cross in simp)
    have crossing: "comma_symbolic_round_receipt p (comma_marker_source marker) = (elapsed,child,Comma_Round_Cross child)"
      using receipt Comma_Round_Cross terminal by simp
    have below: "comma_parent (10^(Suc p)+x) < 10^(Suc p)"
      using comma_symbolic_crossing_parent[OF exponent admitted(1,2) crossing] x
      by (simp add: comma_chart_value_def power_Suc)
    have seam: "comma_marker_seam x"
      using comma_decade_entry_parent_below_scale[of "Suc p" x] exponent x below
      by (simp add: comma_marker_seam_def)
    show ?thesis using seam x Comma_Round_Cross by (auto simp: comma_marker_carrier_def)
  next
    case (Comma_Round_Fork a d)
    have digits: "2 \<le> a" "a \<le> 9" using normalized Comma_Round_Fork by simp_all
    have north: "Comma_Marker_Boundary True a (comma_marker_phase marker) \<in> comma_marker_carrier"
      by (rule comma_marker_boundary_member[OF digits admitted(3)])
    have zero: "Comma_Marker_Boundary False a (comma_marker_phase marker) \<in> comma_marker_carrier"
      by (rule comma_marker_boundary_member[OF digits admitted(3)])
    show ?thesis using Comma_Round_Fork north zero by simp
  next
    case (Comma_Round_Landmine d)
    then show ?thesis by simp
  next
    case Comma_Round_Invalid
    then show ?thesis using normalized by simp
  qed
qed

ML \<open>
  val checked = @{thms comma_marker_carrier_finite comma_marker_boundary_member comma_marker_source_admitted
    comma_marker_actual_round_closed};
  val _ = Comma_Proof_Dependency_Audit.require_paths @{context} "Normalized physical marker closure"
    (Comma_Proof_Dependency_Audit.native_paths @ Comma_Proof_Dependency_Audit.symbolic_release_paths) checked;
\<close>
end
