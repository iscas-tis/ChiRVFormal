package svcore

import chisel3._
import chisel3.util._
import chisel3.experimental._
import rvspeccore.core._
import rvspeccore.checker._

class CombAssume extends ExtModule with HasExtModuleInline {
  val cond = IO(Input(Bool()))
  setInline(
    "CombAssume.sv",
    """module CombAssume(
      |    input  cond
      |);
      |always @* begin
      |    assume(cond);
      |end
      |endmodule
    """.stripMargin
  )
}

class InstAssume(assumeRange: Seq[String])(implicit config: RVConfig) extends RawModule {
  implicit val XLEN: Int = config.XLEN

  val valid      = IO(Input(Bool()))
  val inst       = IO(Input(UInt(config.XLEN.W)))
  val combAssume = Module(new CombAssume)

  val cond = WireDefault(true.B)

  when(valid) {
    val base = RVI(inst)
    val withC = if (assumeRange.contains("C")) base || RVC(inst) else base
    val withM = if (assumeRange.contains("M")) withC || RVM(inst) else withC
    val withB = if (assumeRange.contains("B")) withM || RVB(inst) else withM
    val withMret = if (assumeRange.contains("MRET")) withB || RVPrivileged.MRET(inst) else withB
    cond := (if (assumeRange.contains("Zicsr")) withMret || RVZicsr(inst) else withMret)
  }

  combAssume.cond := cond
}
