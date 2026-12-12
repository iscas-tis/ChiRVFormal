package rvspeccore.core

import chisel3._
import chiseltest._
import org.scalatest.flatspec.AnyFlatSpec

/** Exercise the actual instruction dispatcher and next-state logic. */
class Stage12TransitionHarness(width: Int) extends Module {
  implicit val config: RVConfig = RVConfig(
    XLEN = width,
    extensions = "MC",
    initValue = Map("pc" -> "h8000_0000", "mtvec" -> "h100"),
    functions = Seq("Privileged")
  )
  val io = IO(new Bundle {
    val inst               = Input(UInt(32.W))
    val lhs                = Input(UInt(width.W))
    val rhs                = Input(UInt(width.W))
    val before             = Output(Vec(32, UInt(width.W)))
    val after              = Output(State())
    val exception          = Output(Bool())
    val privilegeUnchanged = Output(Bool())
    val readValid          = Output(Bool())
    val writeValid         = Output(Bool())
  })
  val trans   = Module(new RiscvTrans())
  val initial = State.wireInit()
  for (i <- 1 until 32) initial.reg(i) := (BigInt("76543210", 16) + i).U(width.W)
  initial.reg(1)         := io.lhs
  initial.reg(2)         := io.rhs
  trans.io.now           := initial
  trans.io.inst          := io.inst
  trans.io.valid         := true.B
  trans.io.mem.read.data := 0.U
  io.before              := initial.reg
  io.after               := trans.io.next
  io.exception           := trans.io.commit.exception
  io.privilegeUnchanged  := trans.io.next.privilege.asUInt === initial.privilege.asUInt
  io.readValid           := trans.io.mem.read.valid
  io.writeValid          := trans.io.mem.write.valid
}

class Stage12RegressionSpec extends AnyFlatSpec with ChiselScalatestTester {
  private val pc                       = BigInt("80000000", 16)
  private def mask(width: Int): BigInt = (BigInt(1) << width) - 1
  private def signed(value: BigInt, width: Int): BigInt = {
    val bits = value & mask(width)
    if (bits.testBit(width - 1)) bits - (BigInt(1) << width) else bits
  }
  private def ci(base: Int, rd: Int, immediate: Int): Int =
    base | (rd << 7) | ((immediate & 31) << 2) | ((immediate & 32) << 7)

  for (width <- Seq(32, 64)) {
    behavior of s"RV$width stage-one/two reference regressions"

    it should "implement signed division and remainder edge cases" in {
      test(new Stage12TransitionHarness(width)) { c =>
        val minimum = -(BigInt(1) << (width - 1))
        val operands = Seq(
          (BigInt(1) << 31, BigInt(-1)),
          (minimum, BigInt(-1)),
          (minimum, BigInt(0)),
          (BigInt(-1), BigInt(0)),
          (BigInt(-7), BigInt(3)),
          (BigInt(7), BigInt(-3)),
          (BigInt(0), BigInt(-1)),
          ((BigInt(1) << (width - 1)) - 1, BigInt(1))
        )
        val operationWidths = if (width == 64) Seq(64, 32) else Seq(32)
        for (bits <- operationWidths; remainder <- Seq(false, true); (a, b) <- operands) {
          val aa = signed(a, bits)
          val bb = signed(b, bits)
          val result = if (bb == 0) { if (remainder) aa else BigInt(-1) }
          else if (remainder) aa % bb
          else aa / bb
          val expected    = signed(result, bits) & mask(width)
          val opcode      = if (width == 64 && bits == 32) 0x3b else 0x33
          val funct3      = if (remainder) 6 else 4
          val instruction = 0x02000000 | (2 << 20) | (1 << 15) | (funct3 << 12) | (3 << 7) | opcode
          c.io.lhs.poke((a & mask(width)).U)
          c.io.rhs.poke((b & mask(width)).U)
          c.io.inst.poke(instruction.U)
          c.clock.step()
          withClue(s"width=$width operationWidth=$bits remainder=$remainder a=$a b=$b: ") {
            c.io.after.reg(3).expect(expected.U)
            c.io.after.reg(0).expect(0.U)
            c.io.exception.expect(false.B)
          }
        }
      }
    }

    it should "execute C.EBREAK as an ordinary breakpoint" in {
      test(new Stage12TransitionHarness(width)) { c =>
        c.io.lhs.poke(123.U)
        c.io.rhs.poke(456.U)
        for (instruction <- Seq(BigInt("00100073", 16), BigInt("9002", 16), BigInt("abcd9002", 16))) {
          c.io.inst.poke(instruction.U)
          c.clock.step()
          c.io.exception.expect(true.B)
          c.io.after.privilege.csr.mcause.expect(3.U)
          c.io.after.privilege.csr.mepc.expect(pc.U)
          c.io.after.pc.expect(0x100.U)
          for (i <- 0 until 32) c.io.after.reg(i).expect(c.io.before(i).peek())
          c.io.readValid.expect(false.B)
          c.io.writeValid.expect(false.B)
        }
      }
    }

    it should "accept every affected C HINT without changing architectural state" in {
      val shiftCount = if (width == 32) 32 else 64
      val hints = (
        (0 until 64).map(ci(0x0001, 0, _)) ++   // C.NOP, including its existing HINTs
          (1 until 32).map(ci(0x0001, _, 0)) ++ // C.ADDI rd,0
          (0 until 64).map(ci(0x4001, 0, _)) ++ // C.LI x0,imm
          (1 until 64).map(ci(0x6001, 0, _)) ++ // C.LUI x0,nzimm
          (0 until 8).flatMap(r => Seq(0x8001 | (r << 7), 0x8401 | (r << 7))) ++
          (0 until shiftCount).map(ci(0x0002, 0, _)) ++
          (1 until 32).map(ci(0x0002, _, 0)) ++
          (1 until 32).flatMap(r => Seq(0x8002 | (r << 2), 0x9002 | (r << 2)))
      ).distinct
      test(new Stage12TransitionHarness(width)) { c =>
        c.io.lhs.poke((mask(width) - 7).U)
        c.io.rhs.poke(0x12345.U)
        for (hint <- hints; upper <- Seq(0, 0xabcd)) {
          val instruction = (BigInt(upper) << 16) | hint
          c.io.inst.poke(instruction.U)
          c.clock.step()
          withClue(s"RV$width hint=0x${instruction.toString(16)}: ") {
            c.io.exception.expect(false.B)
            c.io.after.pc.expect((pc + 2).U)
            c.io.privilegeUnchanged.expect(true.B)
            c.io.readValid.expect(false.B)
            c.io.writeValid.expect(false.B)
            for (i <- 0 until 32) c.io.after.reg(i).expect(c.io.before(i).peek())
          }
        }
      }
    }

    it should "keep reserved compressed encodings illegal" in {
      val reserved = Seq(0x0000, 0x4002, 0x6002, 0x6081, 0x6101, 0x8002) ++
        (if (width == 32) Seq(0x1082, 0x9001) else Seq(0x2001))
      test(new Stage12TransitionHarness(width)) { c =>
        c.io.lhs.poke(123.U)
        c.io.rhs.poke(456.U)
        for (instruction <- reserved) {
          c.io.inst.poke(instruction.U)
          c.clock.step()
          withClue(f"RV$width reserved=0x$instruction%x: ") {
            c.io.exception.expect(true.B)
            c.io.after.privilege.csr.mcause.expect(2.U)
          }
        }
      }
    }
  }
}
