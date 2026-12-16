/**
 * FiberPlanaria — 50,000-QNeuron Bioelectric Planaria & Barium Adaptation Lab
 *
 * Models Emmons-Bell et al. (iScience, 2019) & Levin lab bioelectric memory:
 *   - Left Dish (25,000 QNeurons): Control Planarian in Plain Water.
 *   - Right Dish (25,000 QNeurons): Experimental Planarian (starts in Water;
 *     transfer to 1 mM BaCl2 -> Days 0-3 head degeneration -> nested FiberBrain
 *     CRAM channel plasticity -> Days 15-37 BaCl2-insensitive head regrowth!).
 *
 * Controls:
 *   Left-Drag : Scalpel (slice worm anywhere)
 *   B         : Transfer Dish 2 between Water <-> 1 mM BaCl2
 *   O         : Toggle 1-Octanol (gap-junction blocker -> 2-headed attractor)
 *   S         : Slice both heads   |   R : Reset both dishes to Water
 *   V         : Cycle View (Tissue / DiBAC4(3) Vmem / Ion-Channel Adaptation)
 *   +/-       : Sim Speed (1x..8x) |   SPACE : Pause
 */

import batchrenderer.*;

static final int CANVAS_W = 1600;
static final int CANVAS_H = 900;
static final float DOT_SIZE = 7.5f;
static final long LATTICE_SEED = 20261111L;

BatchRenderer renderer;
QuantumLattice qlattice;
EntityList entities;
batchrenderer.FiberPlanaria lab;
PImage cellTex;

boolean paused = false;
float smoothFps = 60f;
float smoothSimMs = 5f;
String statusBanner = "Both worms in Plain Water. Press [B] or click [MOVE DISH 2 -> 1mM BaCl2]!";
int statusTicks = 260;

// Clickable lab buttons
float bBaX = 430, bOctX = 670, bSliceX = 890, bResetX = 1070, bY = 16, bW = 220, bH = 38;

void settings() {
  size(CANVAS_W, CANVAS_H, P2D);
  pixelDensity(1);
}

void setup() {
  surface.setTitle("FiberPlanaria | 50,000-QNeuron Bioelectric Regeneration & Barium Lab");
  frameRate(62);
  textFont(createFont("Monospaced", 12, true));

  renderer = new BatchRenderer(this, batchrenderer.FiberPlanaria.COUNT + 1024);
  qlattice = renderer.createQuantumLattice(batchrenderer.FiberPlanaria.COUNT, LATTICE_SEED);
  entities = renderer.createEntityList(batchrenderer.FiberPlanaria.COUNT);
  for (int i = 0; i < batchrenderer.FiberPlanaria.COUNT; i++) {
    entities.spawn(-200, -200, DOT_SIZE, DOT_SIZE, 0xFFD97706);
  }

  cellTex = buildCellTex(24);
  lab = new batchrenderer.FiberPlanaria(qlattice, width, height);
}

void draw() {
  background(9, 14, 24);

  if (mousePressed && mouseButton == LEFT && mouseY > 80) {
    lab.sliceAtScreen(pmouseX, pmouseY, mouseX, mouseY);
  }

  if (!paused) {
    lab.step(entities, DOT_SIZE);
    smoothSimMs = lerp(smoothSimMs, lab.getLastStepMs(), 0.15f);
  }

  // Draw Petri dishes
  drawDishFrame(0, 40, 96, width * 0.5f - 60, height - 120);
  drawDishFrame(1, width * 0.5f + 20, 96, width * 0.5f - 60, height - 120);

  renderer.begin();
  renderer.drawEntities(entities, cellTex);
  renderer.end();

  smoothFps = lerp(smoothFps, frameRate, 0.10f);
  drawLabHeaderAndTelemetry();
  if (statusTicks > 0) statusTicks--;
}

void drawDishFrame(int dish, float x, float y, float w, float h) {
  boolean ba = lab.isBarium(dish);
  boolean oct = lab.isOctanol(dish);
  noStroke();
  fill(ba ? color(28, 18, 34) : color(13, 22, 36));
  rect(x, y, w, h, 18);
  stroke(ba ? color(244, 63, 94, 170) : (oct ? color(168, 85, 247, 170) : color(56, 189, 248, 120)));
  strokeWeight(2);
  noFill();
  rect(x, y, w, h, 18);
  noStroke();

  textAlign(LEFT, TOP);
  fill(ba ? 0xFFFB7185 : 0xFF38BDF8);
  String title = (dish == 0) ? "DISH 1: WATER CONTROL"
               : (ba ? "DISH 2: 1 mM BaCl2 (K+ BLOCKED!)" : "DISH 2: EXPERIMENTAL (WATER)");
  if (oct) title += " + 1-OCTANOL";
  text(title, x + 16, y + 12);

  fill(203, 213, 225);
  text(String.format("Day: %5.1f  |  Head: %5.1f%%  |  HeadV: %5.1f mV  |  TailV: %5.1f mV  |  Adapt: %4.1f%%",
      lab.getSimDay(dish), lab.getHeadIntegrity(dish), lab.getMeanHeadVmem(dish),
      lab.getMeanTailVmem(dish), lab.getChannelAdaptPct(dish)), x + 16, y + 32);
}

void drawLabHeaderAndTelemetry() {
  noStroke();
  fill(8, 12, 22, 235);
  rect(0, 0, width, 78);
  stroke(51, 65, 85);
  line(0, 78, width, 78);
  noStroke();

  textAlign(LEFT, TOP);
  fill(226, 240, 255);
  text("FIBERPLANARIA | 50k QNeurons", 20, 14);
  String vStr = (lab.getViewMode() == batchrenderer.FiberPlanaria.VIEW_BIO) ? "Tissue"
              : (lab.getViewMode() == batchrenderer.FiberPlanaria.VIEW_VMEM) ? "Vmem (mV)" : "Channel Adapt";
  fill(148, 163, 184);
  text(String.format("%.1f FPS | Sim %.1f ms | %dx | %s", smoothFps, smoothSimMs, lab.getSimSpeed(), vStr), 20, 38);

  drawBtn(bBaX, bY, bW, bH, lab.isBarium(1) ? "DISH 2 -> WATER (B)" : "DISH 2 -> 1mM BaCl2 (B)",
          lab.isBarium(1) ? 0xFF0284C7 : 0xFFE11D48);
  drawBtn(bOctX, bY, 200, bH, lab.isOctanol(1) ? "OCTANOL: ON (O)" : "1-OCTANOL (O)",
          lab.isOctanol(1) ? 0xFF9333EA : 0xFF475569);
  drawBtn(bSliceX, bY, 160, bH, "SLICE HEADS (S)", 0xFFD97706);
  drawBtn(bResetX, bY, 130, bH, "RESET (R)", 0xFF334155);

  fill(148, 163, 184);
  textAlign(RIGHT, TOP);
  text("L-Drag: Scalpel | V: View | +/-: Speed | SPACE: Pause", width - 20, 28);
  textAlign(LEFT, TOP);

  if (statusTicks > 0 && statusBanner != null) {
    float tw = textWidth(statusBanner) + 32;
    fill(10, 22, 38, 220);
    rect((width - tw) * 0.5f, height - 38, tw, 26, 8);
    fill(115, 245, 210);
    textAlign(CENTER, CENTER);
    text(statusBanner, width * 0.5f, height - 25);
    textAlign(LEFT, TOP);
  }
}

void drawBtn(float x, float y, float w, float h, String lbl, int col) {
  boolean hover = mouseX >= x && mouseX <= x + w && mouseY >= y && mouseY <= y + h;
  fill(hover ? lerpColor(col, 0xFFFFFFFF, 0.15f) : col);
  rect(x, y, w, h, 8);
  fill(255);
  textAlign(CENTER, CENTER);
  text(lbl, x + w * 0.5f, y + h * 0.5f);
  textAlign(LEFT, TOP);
}

PImage buildCellTex(int size) {
  PImage img = createImage(size, size, ARGB);
  img.loadPixels();
  float half = (size - 1) * 0.5f, invR = 1.0f / (size * 0.5f);
  for (int y = 0; y < size; y++) {
    for (int x = 0; x < size; x++) {
      float dx = (x - half) * invR, dy = (y - half) * invR;
      float d = sqrt(dx * dx + dy * dy);
      if (d >= 1.0f) img.pixels[y * size + x] = 0;
      else {
        int al = constrain(round(constrain((1.0f - d * d) * 1.4f, 0f, 1f) * 255f), 0, 255);
        img.pixels[y * size + x] = (al << 24) | 0x00FFFFFF;
      }
    }
  }
  img.updatePixels();
  return img;
}

void mousePressed() {
  if (mouseY <= 78) {
    if (mouseX >= bBaX && mouseX <= bBaX + bW) toggleBarium();
    else if (mouseX >= bOctX && mouseX <= bOctX + 200) toggleOctanol();
    else if (mouseX >= bSliceX && mouseX <= bSliceX + 160) { lab.sliceHead(0); lab.sliceHead(1); setBanner("Amputated both heads!", 120); }
    else if (mouseX >= bResetX && mouseX <= bResetX + 130) { lab.resetBothDishes(); setBanner("Reset both dishes to Plain Water", 120); }
  }
}

void toggleBarium() {
  boolean next = !lab.isBarium(1);
  lab.setBarium(1, next);
  setBanner(next ? "Dish 2 moved to 1 mM BaCl2! Watch head degenerate (Days 0-3) then adapt & regrow!" : "Dish 2 returned to Plain Water", 220);
}

void toggleOctanol() {
  boolean next = !lab.isOctanol(1);
  lab.setOctanol(1, next);
  setBanner(next ? "1-Octanol ON in Dish 2: Gap junctions blocked -> 2-Headed Attractor!" : "1-Octanol washed out (bioelectric memory persists!)", 200);
}

void keyPressed() {
  if (key == ' ') { paused = !paused; }
  else if (key == 'b' || key == 'B') toggleBarium();
  else if (key == 'o' || key == 'O') toggleOctanol();
  else if (key == 's' || key == 'S') { lab.sliceHead(0); lab.sliceHead(1); setBanner("Amputated both heads!", 120); }
  else if (key == 'r' || key == 'R') { lab.resetBothDishes(); setBanner("Reset both dishes to Plain Water", 120); }
  else if (key == 'v' || key == 'V') { lab.setViewMode((lab.getViewMode() + 1) % 3); }
  else if (key == '=' || key == '+') { lab.setSimSpeed(lab.getSimSpeed() + 1); }
  else if (key == '-' || key == '_') { lab.setSimSpeed(lab.getSimSpeed() - 1); }
}

void setBanner(String msg, int ticks) { statusBanner = msg; statusTicks = ticks; }
