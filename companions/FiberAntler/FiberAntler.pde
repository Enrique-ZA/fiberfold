/**
 * FiberAntler — 50,000-QNeuron Deer Antler "Trophic Memory" Simulator
 *
 * Models Bubenik & Pavlansky (1965) & Lobo, Solano, Bubenik & Levin (2014):
 *   - Left Bay (25k QNeurons): Uninjured Control Antler.
 *   - Right Bay (25k QNeurons): Experimental Antler — notch it anywhere!
 *     A callus forms and fires a retrograde bioelectric pulse down into the
 *     permanent Pedicle CA. After shedding, the Pedicle CA regrows an ectopic
 *     tine at the exact notch site for ~3-5 years until pedicle cell turnover
 *     restores factory settings!
 *
 * Controls:
 *   Left-Drag : Notch antler anywhere
 *   N         : Notch Right Antler (mid-beam)
 *   Y         : Shed & Next Year (pedicle cell turnover!)
 *   A         : Toggle Auto-Seasons ON/OFF
 *   V         : Toggle View (Tissue <-> Pedicle CA & Retrograde Signal)
 *   R         : Reset to Year 1   |   SPACE : Pause
 */

import batchrenderer.*;

static final int CANVAS_W = 1600;
static final int CANVAS_H = 900;
static final float DOT_SIZE = 7.5f;
static final long LATTICE_SEED = 20261212L;

BatchRenderer renderer;
QuantumLattice qlattice;
EntityList entities;
batchrenderer.FiberAntler antler;
PImage cellTex;

boolean paused = false;
float smoothFps = 60f;
float smoothSimMs = 2f;
String statusBanner = "Click/Drag on Right Antler (or press N) to notch it, then Shed & Next Year (Y)!";
int statusTicks = 280;

float bNotchX = 420, bShedX = 630, bAutoX = 840, bResetX = 1040, bY = 16, bH = 38;

void settings() {
  size(CANVAS_W, CANVAS_H, P2D);
  pixelDensity(1);
}

void setup() {
  surface.setTitle("FiberAntler | 50,000-QNeuron Trophic Memory & Pedicle CA Lab");
  frameRate(62);
  textFont(createFont("Monospaced", 12, true));

  renderer = new BatchRenderer(this, batchrenderer.FiberAntler.COUNT + 1024);
  qlattice = renderer.createQuantumLattice(batchrenderer.FiberAntler.COUNT, LATTICE_SEED);
  entities = renderer.createEntityList(batchrenderer.FiberAntler.COUNT);
  for (int i = 0; i < batchrenderer.FiberAntler.COUNT; i++) {
    entities.spawn(-200, -200, DOT_SIZE, DOT_SIZE, 0xFFD97706);
  }

  cellTex = buildCellTex(24);
  antler = new batchrenderer.FiberAntler(qlattice, width, height);
}

void draw() {
  background(9, 14, 24);

  if (mousePressed && mouseButton == LEFT && mouseY > 85) {
    antler.notchAtScreen(mouseX, mouseY);
  }

  if (!paused) {
    antler.step(entities, DOT_SIZE);
    smoothSimMs = lerp(smoothSimMs, antler.getLastStepMs(), 0.15f);
  }

  drawBayFrame(0, 40, 96, width * 0.5f - 60, height - 120);
  drawBayFrame(1, width * 0.5f + 20, 96, width * 0.5f - 60, height - 120);

  renderer.begin();
  renderer.drawEntities(entities, cellTex);
  renderer.end();

  smoothFps = lerp(smoothFps, frameRate, 0.10f);
  drawHeader();
  if (statusTicks > 0) statusTicks--;
}

void drawBayFrame(int bay, float x, float y, float w, float h) {
  noStroke();
  fill(13, 22, 36);
  rect(x, y, w, h, 18);
  stroke(bay == 0 ? color(56, 189, 248, 120) : color(250, 204, 21, 130));
  strokeWeight(2);
  noFill();
  rect(x, y, w, h, 18);
  noStroke();

  textAlign(LEFT, TOP);
  fill(bay == 0 ? 0xFF38BDF8 : 0xFFFACC15);
  text(bay == 0 ? "BAY 1: CONTROL ANTLER" : "BAY 2: EXPERIMENTAL ANTLER", x + 16, y + 12);

  fill(203, 213, 225);
  text(String.format("Year: %d  |  Growth: %3.0f%%  |  Pedicle CA Mem: %4.1f%%  |  Ectopic Tines: %d",
      antler.getYear(), antler.getGrowthPct(), antler.getPedicleMemPct(bay),
      antler.getEctopicTineCount(bay)), x + 16, y + 32);
}

void drawHeader() {
  noStroke();
  fill(8, 12, 22, 235);
  rect(0, 0, width, 78);
  stroke(51, 65, 85);
  line(0, 78, width, 78);
  noStroke();

  textAlign(LEFT, TOP);
  fill(226, 240, 255);
  text("FIBERANTLER | 50k QNeurons", 20, 14);
  String vStr = (antler.getViewMode() == batchrenderer.FiberAntler.VIEW_TISSUE) ? "Tissue" : "CA Signal";
  fill(148, 163, 184);
  text(String.format("%.1f FPS | Sim %.1f ms | %s", smoothFps, smoothSimMs, vStr), 20, 38);

  drawBtn(bNotchX, bY, 195, bH, "NOTCH RIGHT (N)", 0xFFE11D48);
  drawBtn(bShedX, bY, 195, bH, "SHED & NEXT YR (Y)", 0xFFD97706);
  drawBtn(bAutoX, bY, 185, bH, antler.isAutoSeasons() ? "AUTO-YR: ON (A)" : "AUTO-YR: OFF (A)",
          antler.isAutoSeasons() ? 0xFF16A34A : 0xFF475569);
  drawBtn(bResetX, bY, 125, bH, "RESET (R)", 0xFF334155);

  fill(148, 163, 184);
  textAlign(RIGHT, TOP);
  text("L-Drag: Notch | V: View | SPACE: Pause", width - 20, 28);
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
    if (mouseX >= bNotchX && mouseX <= bNotchX + 195) {
      antler.notchAntler(1, 0.42f, -1f);
      setBanner("Notched Right Antler! Retrograde signal -> Pedicle CA!", 180);
    } else if (mouseX >= bShedX && mouseX <= bShedX + 195) {
      antler.shedAndNextYear();
      setBanner("Shed antlers! Year " + antler.getYear() + " growing from Pedicle CA!", 180);
    } else if (mouseX >= bAutoX && mouseX <= bAutoX + 185) {
      antler.setAutoSeasons(!antler.isAutoSeasons());
    } else if (mouseX >= bResetX && mouseX <= bResetX + 125) {
      antler.resetBothBays();
      setBanner("Reset both bays to Year 1", 120);
    }
  }
}

void keyPressed() {
  if (key == ' ') paused = !paused;
  else if (key == 'n' || key == 'N') {
    antler.notchAntler(1, 0.42f, -1f);
    setBanner("Notched Right Antler! Retrograde signal -> Pedicle CA!", 180);
  } else if (key == 'y' || key == 'Y') {
    antler.shedAndNextYear();
    setBanner("Shed antlers! Year " + antler.getYear() + " growing from Pedicle CA!", 180);
  } else if (key == 'a' || key == 'A') antler.setAutoSeasons(!antler.isAutoSeasons());
  else if (key == 'v' || key == 'V') antler.setViewMode((antler.getViewMode() + 1) % 2);
  else if (key == 'r' || key == 'R') { antler.resetBothBays(); setBanner("Reset to Year 1", 120); }
}

void setBanner(String msg, int ticks) { statusBanner = msg; statusTicks = ticks; }
