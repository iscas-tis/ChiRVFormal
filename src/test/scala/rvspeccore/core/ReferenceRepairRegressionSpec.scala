package rvspeccore.core

import chisel3._
import chisel3.util._
import chiseltest._
import org.scalatest.flatspec.AnyFlatSpec
import rvspeccore.core.tool.MMU

/** Exercise production translation and instruction execution, not copied RTL.
  */
class ReferenceRepairRegressionSpec extends AnyFlatSpec with ChiselScalatestTester {
  private class WalkHarness
      extends BaseCore()(RVConfig("XLEN" -> 64, "extensions" -> Seq("S", "U"), "functions" -> Seq("Privileged", "TLB")))
      with MMU {
    val io = IO(new Bundle {
      val address = Input(UInt(64.W))
      val mode    = Input(UInt(2.W))
      val status  = Input(UInt(64.W))
      val access  = Input(UInt(2.W))
      val ptes    = Input(Vec(6, UInt(64.W)))
      val dataOK  = Output(Bool())
      val fetchOK = Output(Bool())
      val dataPA  = Output(UInt(64.W))
      val fetchPA = Output(UInt(64.W))
    })
    now                       := State.wireInit()
    now.privilege.mode        := io.mode
    now.privilege.csr.mstatus := io.status
    now.privilege.csr.satp    := (BigInt(8) << 60).U
    next                      := now
    inst                      := 0.U
    setpc                     := false.B
    iFetchpc                  := 0.U
    commit                    := 0.U.asTypeOf(CommitIO())
    mem                       := 0.U.asTypeOf(MemIO())
    tlb.get                   := 0.U.asTypeOf(TLBIO())
    for (i <- 0 until 6) tlb.get.Anotherread(i).data := io.ptes(i)
    val data  = PageTableWalk(io.address, io.access, io.mode)
    val fetch = PageTableWalkIFetch(io.address)
    io.dataOK  := data._1
    io.dataPA  := data._2
    io.fetchOK := fetch._1
    io.fetchPA := fetch._2
  }

  private class TransitionHarness(
      xlen: Int,
      compressed: Boolean = true,
      translate: Boolean = false,
      clocked: Boolean = false
  ) extends Module {
    implicit val config: RVConfig = RVConfig(
      "XLEN"       -> xlen,
      "extensions" -> (Seq("Zicsr", "S", "U") ++ (if (compressed) Seq("C") else Seq.empty)),
      "functions"  -> (Seq("Privileged") ++ (if (translate) Seq("TLB") else Seq.empty))
    )
    val io = IO(new Bundle {
      val instruction = Input(UInt(32.W))
      val valid       = Input(Bool())
      val initialize  = Input(Bool())
      val mode        = Input(UInt(2.W))
      val status      = Input(UInt(xlen.W))
      val satp        = Input(UInt(xlen.W))
      val epc         = Input(UInt(xlen.W))
      val operand     = Input(UInt(xlen.W))
      val delegation  = Input(UInt(xlen.W))
      val cycle       = Input(UInt(64.W))
      val retired     = Input(UInt(64.W))
      val inhibit     = Input(UInt(xlen.W))
      val nextCycle   = Output(UInt(64.W))
      val nextRetired = Output(UInt(64.W))
      val nextStatus  = Output(UInt(xlen.W))
      val nextSatp    = Output(UInt(xlen.W))
      val nextEpc     = Output(UInt(xlen.W))
      val nextPC      = Output(UInt(xlen.W))
      val nextMode    = Output(UInt(2.W))
      val destination = Output(UInt(xlen.W))
      val stval       = Output(UInt(xlen.W))
      val exception   = Output(Bool())
      val cause       = Output(UInt(64.W))
    })
    val initial = State.wireInit()
    initial.privilege.mode         := io.mode
    initial.privilege.csr.mstatus  := io.status
    initial.privilege.csr.satp     := io.satp
    initial.privilege.csr.sepc     := io.epc
    initial.privilege.csr.mepc     := io.epc
    initial.privilege.csr.stval    := 0x55.U
    initial.privilege.csr.medeleg  := io.delegation
    initial.privilege.csr.mcycle   := io.cycle(xlen - 1, 0)
    initial.privilege.csr.minstret := io.retired(xlen - 1, 0)
    if (xlen == 32) {
      initial.privilege.csr.mcycleh   := io.cycle(63, 32)
      initial.privilege.csr.minstreth := io.retired(63, 32)
    }
    initial.privilege.csr.mcountinhibit := io.inhibit
    initial.reg(1)                      := io.operand
    initial.reg(2)                      := 0x777.U
    val after             = Wire(State())
    val observedException = Wire(Bool())
    val observedCause     = Wire(UInt(64.W))
    if (clocked) {
      val core = Module(new RiscvCore())
      core.io.sync.valid    := io.initialize
      core.io.sync.bits     := initial
      core.io.valid         := io.valid && !io.initialize
      core.io.inst          := io.instruction
      core.io.mem.read.data := 0.U
      core.io.tlb.foreach(t => (0 until 6).foreach(i => t.Anotherread(i).data := 0xcf.U))
      after             := core.io.now
      observedException := RegEnable(core.io.event.valid, false.B, !io.initialize)
      observedCause     := RegEnable(core.io.event.cause, 0.U, !io.initialize)
    } else {
      val core = Module(new RiscvTrans())
      core.io.now           := initial
      core.io.valid         := io.valid
      core.io.inst          := io.instruction
      core.io.mem.read.data := 0.U
      core.io.tlb.foreach(t => (0 until 6).foreach(i => t.Anotherread(i).data := 0xcf.U))
      after             := core.io.next
      observedException := core.io.commit.exception
      observedCause     := core.io.event.cause
    }
    io.nextCycle := (if (xlen == 32) Cat(after.privilege.csr.mcycleh, after.privilege.csr.mcycle)
                     else after.privilege.csr.mcycle)
    io.nextRetired := (if (xlen == 32) Cat(after.privilege.csr.minstreth, after.privilege.csr.minstret)
                       else after.privilege.csr.minstret)
    io.nextStatus  := after.privilege.csr.mstatus
    io.nextSatp    := after.privilege.csr.satp
    io.nextEpc     := after.privilege.csr.sepc
    io.nextPC      := after.pc
    io.nextMode    := after.privilege.mode
    io.destination := after.reg(2)
    io.stval       := after.privilege.csr.stval
    io.exception   := observedException
    io.cause       := observedCause
  }

  private def csr(address: Int, function: Int = 1, source: Int = 1, rd: Int = 2): BigInt =
    (BigInt(address) << 20) | (BigInt(source) << 15) | (BigInt(function) << 12) | (BigInt(rd) << 7) | 0x73
  private def init(c: TransitionHarness): Unit = {
    c.io.instruction.poke(0x13.U); c.io.initialize.poke(false.B); c.io.valid.poke(true.B); c.io.mode.poke(3.U)
    c.io.status.poke(0.U); c.io.satp.poke(0.U); c.io.epc.poke(0x1003.U)
    c.io.operand.poke(0.U); c.io.delegation.poke(0.U)
    c.io.cycle.poke(40.U); c.io.retired.poke(10.U); c.io.inhibit.poke(0.U)
  }

  behavior of "Sv39 reference repair"
  it should "translate all page sizes and full-width PPNs, rejecting misaligned leaves" in {
    test(new WalkHarness) { c =>
      c.io.mode.poke(1.U); c.io.status.poke(0.U); c.io.access.poke(1.U)
      def install(level: Int, ppn: BigInt, flags: Int = 0xcf): Unit = {
        val path = Seq(BigInt(0x8401), BigInt(0x8801), BigInt(0)).toArray
        path(2 - level) = (ppn << 10) | flags
        for (i <- 0 until 6) c.io.ptes(i).poke(path(i % 3).U)
      }
      for (level <- 0 to 2) {
        val ppn = (BigInt(1) << 43) | (BigInt(1) << 32) | (BigInt(1) << (9 * level))
        for (va <- Seq(BigInt(0x12345abc), BigInt("ffffffc012345abc", 16))) {
          install(level, ppn); c.io.address.poke(va.U); c.clock.step()
          val expected = (ppn << 12) | (va & ((BigInt(1) << (12 + 9 * level)) - 1))
          c.io.dataOK.expect(true.B); c.io.fetchOK.expect(true.B)
          c.io.dataPA.expect(expected.U); c.io.fetchPA.expect(expected.U)
        }
      }
      install(1, 0); c.io.address.poke(0x1000.U); c.clock.step()
      c.io.dataPA.expect(0x1000.U); c.io.fetchPA.expect(0x1000.U)
      for ((level, ppn) <- Seq(1 -> BigInt(1), 2 -> BigInt(1), 2 -> BigInt(512))) {
        install(level, ppn); c.clock.step()
        c.io.dataOK.expect(false.B); c.io.fetchOK.expect(false.B)
      }
      install(0, 0)
      for (va <- Seq(BigInt(1) << 39, BigInt(1) << 38)) {
        c.io.address.poke(va.U); c.clock.step()
        c.io.dataOK.expect(false.B); c.io.fetchOK.expect(false.B)
      }
    }
  }

  it should "enforce X, U, SUM and MXR independently for instruction and data accesses" in {
    test(new WalkHarness) { c =>
      c.io.address.poke(0x1000.U); c.io.access.poke(1.U)
      for (i <- 0 until 6) c.io.ptes(i).poke(0.U)
      // Top-level aligned leaf: no lower PPN bits obscure permission behavior.
      for (
        (mode, status, flags, dataOK, fetchOK) <- Seq(
          (1, BigInt(0), 0xc3, true, false),
          (1, BigInt(0), 0xc9, false, true),
          (1, BigInt(1) << 19, 0xc9, true, true),
          (1, BigInt(0), 0xdf, false, false),
          (1, BigInt(1) << 18, 0xdf, true, false),
          (0, BigInt(0), 0xcf, false, false),
          (0, BigInt(0), 0xdf, true, true)
        )
      ) {
        c.io.mode.poke(mode.U); c.io.status.poke(status.U)
        c.io.ptes(0).poke(flags.U); c.io.ptes(3).poke(flags.U); c.clock.step()
        c.io.dataOK.expect(dataOK.B); c.io.fetchOK.expect(fetchOK.B)
      }
      c.io.mode.poke(1.U); c.io.status.poke(0.U); c.io.access.poke(2.U)
      c.io.ptes(0).poke(0xc3.U); c.clock.step(); c.io.dataOK.expect(false.B)
    }
  }

  behavior of "Privileged reference repair"
  it should "reject unsupported SATP modes after read-modify-write, retaining the whole old word" in {
    test(new TransitionHarness(64, translate = true)) { c =>
      init(c)
      val sv39 = (BigInt(8) << 60) | 0x123
      for (function <- Seq(1, 2)) {
        c.io.satp.poke((if (function == 1) BigInt(0x55) else sv39).U)
        c.io.operand.poke((if (function == 1) (BigInt(9) << 60) | 0x777 else BigInt(1) << 60).U)
        c.io.instruction.poke(csr(0x180, function).U); c.clock.step()
        c.io.exception.expect(false.B)
        c.io.nextSatp.expect((if (function == 1) BigInt(0x55) else sv39).U)
      }
      c.io.satp.poke(0.U); c.io.operand.poke(sv39.U)
      c.io.instruction.poke(csr(0x180).U); c.clock.step(); c.io.nextSatp.expect(sv39.U)
      c.io.satp.poke(sv39.U); c.io.operand.poke(0.U)
      for (function <- Seq(1, 2, 3, 5, 6, 7)) {
        c.io.instruction.poke(csr(0x180, function, 1).U)
        c.clock.step(); c.io.exception.expect(false.B)
        val value    = if (function >= 5) BigInt(1) else BigInt(0)
        val expected = (function & 3) match { case 1 => value; case 2 => sv39 | value; case 3 => sv39 & ~value }
        c.io.nextSatp.expect(expected.U)
      }
    }
  }

  it should "normalize reserved MPP, mask SEPC and clear MPRV on MRET below M" in {
    test(new TransitionHarness(64)) { c =>
      init(c); c.io.operand.poke(0x1000.U); c.io.instruction.poke(csr(0x300).U)
      c.clock.step(); c.io.nextStatus.expect(0x1800.U)
      for (mode <- Seq(0, 1, 3)) {
        c.io.operand.poke((mode << 11).U); c.clock.step(); c.io.nextStatus.expect((mode << 11).U)
      }
      c.io.operand.poke(3.U); c.io.instruction.poke(csr(0x141).U)
      c.clock.step(); c.io.nextEpc.expect(2.U)
      c.io.epc.poke(3.U); c.io.instruction.poke(csr(0x141, 2, 0).U)
      c.clock.step(); c.io.destination.expect(2.U)
      c.io.status.poke((BigInt(1) << 17).U); c.io.instruction.poke(0x30200073.U)
      c.clock.step(); c.io.exception.expect(false.B); c.io.nextMode.expect(0.U)
      assert((c.io.nextStatus.peek().litValue & (BigInt(1) << 17)) == 0)
      c.io.nextPC.expect(2.U)
      c.io.status.poke(((BigInt(1) << 17) | 0x1800).U); c.clock.step()
      c.io.nextMode.expect(3.U)
      assert((c.io.nextStatus.peek().litValue & (BigInt(1) << 17)) != 0)
      c.io.mode.poke(1.U); c.io.status.poke(0.U); c.io.delegation.poke(8.U)
      c.io.instruction.poke(0x00100073.U); c.clock.step()
      c.io.exception.expect(true.B); c.io.cause.expect(3.U); c.io.stval.expect(0.U)
    }
  }

  it should "mask SEPC bit1 on reads and SRET when C is absent" in {
    test(new TransitionHarness(64, false)) { c =>
      init(c); c.io.epc.poke(3.U); c.io.instruction.poke(csr(0x141, 2, 0).U)
      c.clock.step(); c.io.destination.expect(0.U)
      c.io.mode.poke(1.U); c.io.instruction.poke(0x10200073.U)
      c.clock.step(); c.io.exception.expect(false.B); c.io.nextPC.expect(0.U)
    }
  }

  for (xlen <- Seq(32, 64)) {
    it should s"count reference cycles and successful retirement with write priority in RV$xlen" in {
      test(new TransitionHarness(xlen, clocked = true)) { c =>
        def step(): Unit = {
          c.io.initialize.poke(true.B); c.clock.step()
          c.io.initialize.poke(false.B); c.clock.step()
        }
        init(c); step(); c.io.nextCycle.expect(41.U); c.io.nextRetired.expect(11.U)
        c.io.valid.poke(false.B); step(); c.io.nextCycle.expect(41.U); c.io.nextRetired.expect(10.U)
        c.io.valid.poke(true.B); c.io.instruction.poke(0.U); step()
        c.io.exception.expect(true.B); c.io.nextRetired.expect(10.U)
        c.io.instruction.poke(0x13.U); c.io.inhibit.poke(5.U); step()
        c.io.nextCycle.expect(40.U); c.io.nextRetired.expect(10.U)
        c.io.inhibit.poke(0.U); c.io.operand.poke(99.U)
        c.io.instruction.poke(csr(0xb00).U); step()
        c.io.nextCycle.expect(99.U); c.io.destination.expect(40.U)
        c.io.instruction.poke(csr(0xb02).U); step(); c.io.nextRetired.expect(99.U)
        c.io.instruction.poke(csr(0xc00, 2, 0).U); step(); c.io.destination.expect(40.U)
        c.io.instruction.poke(0x13.U); c.io.cycle.poke(BigInt("ffffffff", 16).U)
        c.io.retired.poke(BigInt("ffffffff", 16).U); step()
        c.io.nextCycle.expect((BigInt(1) << 32).U); c.io.nextRetired.expect((BigInt(1) << 32).U)
        val full = (BigInt(1) << 64) - 1
        c.io.cycle.poke(full.U); c.io.retired.poke(full.U); step()
        c.io.nextCycle.expect(0.U); c.io.nextRetired.expect(0.U)
        if (xlen == 32) {
          c.io.cycle.poke(40.U); c.io.retired.poke(10.U)
          c.io.instruction.poke(csr(0xb80).U); step()
          c.io.nextCycle.expect(((BigInt(99) << 32) | 40).U)
          c.io.instruction.poke(csr(0xb82).U); step()
          c.io.nextRetired.expect(((BigInt(99) << 32) | 10).U)
        }
      }
    }
  }
}
