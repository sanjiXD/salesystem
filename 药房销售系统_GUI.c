/*======================================================================
 *  文件名称：药房销售系统_GUI.c
 *  课题名称：程序设计题9 —— 药房销售系统（图形界面版）
 *  主要功能：Win32 图形界面实现题目要求的全部功能：药品入库、查询库存与销量、
 *            修改、删除、临期药品提醒、库存预警、模拟销售（收银）、销售统计报表、
 *            数据文件持久化。
 *  编译环境：zig cc (clang 前端) / MinGW-w64 gcc (C99)
 *     zig cc -std=c99 -O2 -Wall -Wextra -mwindows 药房销售系统_GUI.c \
 *            -o 药房销售系统GUI.exe -lcomctl32 -lgdi32 -luser32
 *  数据文件：drugs.txt（药品档案） sales.txt（销售流水） config.txt（参数）
 *            与控制台版共用同一套数据文件，保存在可执行文件所在目录
 *====================================================================*/
#define _CRT_SECURE_NO_WARNINGS
#ifndef UNICODE
#define UNICODE
#endif
#ifndef _UNICODE
#define _UNICODE
#endif

#include <windows.h>
#include <commctrl.h>
#include <wchar.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <ctype.h>
#include <math.h>

/*=============================== 常量定义 ===========================*/
#define MAX_NAME    40      /* 药品名称最大字节数 */
#define MAX_CAT     24      /* 分类名称最大字节数 */
#define MAX_SPEC    28      /* 规格描述最大字节数 */
#define MAX_UNIT    12      /* 计量单位最大字节数 */
#define MAX_SHELF   12      /* 货位号最大字节数 */
#define MAX_DATE    11      /* 日期字符串长度 "YYYY-MM-DD" + '\0' */
#define MAX_DT      20      /* 日期时间字符串长度 "YYYY-MM-DD HH:MM" + '\0' */
#define MAX_LINE    512     /* 读文件时单行缓冲区大小 */
#define MAX_PATHBUF 600     /* 拼装文件全路径的缓冲区大小 */

#define FILE_DRUG   "drugs.txt"    /* 药品档案文件名 */
#define FILE_SALE   "sales.txt"    /* 销售流水文件名 */
#define FILE_CFG    "config.txt"   /* 系统参数文件名 */

#define NEAR_DAYS_DEFAULT 180      /* 临期预警默认天数（小于该天数视为临期） */

/*=============================== 数据结构 ===========================*/

/* 药品档案结点：采用单链表存储，便于动态增删 */
typedef struct Drug {
    int    id;                  /* 药品编号（系统自动生成的流水号） */
    char   name[MAX_NAME];      /* 药品名称，如“阿莫西林胶囊” */
    char   category[MAX_CAT];   /* 功能分类，如“抗生素”“感冒用药” */
    char   spec[MAX_SPEC];      /* 规格，如“0.25g*24粒” */
    char   unit[MAX_UNIT];      /* 计量单位，如“盒”“瓶”“支” */
    double price;               /* 零售单价（元） */
    int    stock;               /* 当前库存量（单位同 unit） */
    int    sold;                /* 累计销售量（自上架以来的总销量） */
    int    lowLimit;            /* 库存下限，低于该值触发补货预警 */
    char   produceDate[MAX_DATE]; /* 生产日期，格式 YYYY-MM-DD */
    int    validMonths;         /* 有效期（月），用于推算失效日期 */
    char   shelf[MAX_SHELF];    /* 货位号，如“A-03-2” */
    struct Drug *next;          /* 指向下一个药品结点，尾结点为 NULL */
} Drug;

/* 销售流水结点：每完成一次模拟销售生成一条记录，用于统计报表 */
typedef struct SaleRecord {
    char   drugName[MAX_NAME];  /* 售出药品名称 */
    char   category[MAX_CAT];   /* 售出药品所属分类 */
    int    qty;                 /* 本次销售数量 */
    double amount;              /* 本次销售金额（元） */
    char   dateTime[MAX_DT];    /* 销售时间，格式 YYYY-MM-DD HH:MM */
    struct SaleRecord *next;    /* 指向下一条流水，尾结点为 NULL */
} SaleRecord;

/* 报表聚合用的临时结构：按分类或按药品汇总销售数据 */
typedef struct SumItem {
    char   key[MAX_NAME];       /* 汇总关键字（分类名或药品名） */
    int    qty;                 /* 合计销售数量 */
    double amount;              /* 合计销售金额（元） */
    int    times;               /* 销售笔数 */
} SumItem;

/* 临期报表用的临时结构：把药品指针与剩余天数组装在一起便于排序 */
typedef struct ExpiryPair {
    Drug *drug;                 /* 指向药品结点 */
    int   daysLeft;             /* 距失效日期的剩余天数，负数表示已过期 */
} ExpiryPair;

/*=============================== 全局变量 ===========================*/
static Drug       *g_drugHead = NULL;   /* 药品链表头指针 */
static SaleRecord *g_saleHead = NULL;   /* 销售流水链表头指针 */
static int         g_nearDays = NEAR_DAYS_DEFAULT; /* 临期预警天数阈值 */
static int         g_seqId    = 1;      /* 下一个可用的药品编号 */
static char        g_dataDir[MAX_PATHBUF] = ""; /* 数据文件所在目录（系统 ANSI 编码，供 fopen 使用） */
static char        g_dataDirShow[MAX_PATHBUF * 2] = ""; /* 数据目录的 UTF-8 形式，仅供显示 */

static int isLeapYear(int year);
static int daysInMonth(int year, int month);
static int parseDate(const char *text, int *y, int *m, int *d);
static void addMonths(const char *date, int months, char *out);
static int daysUntil(const char *date);
static void todayString(char *buf, int size);
static void nowString(char *buf, int size);
static void ansiToUtf8(const char *src, char *dst, int size);
static void utf8ToAnsi(const char *src, char *dst, int size);
static void initDataDir(void);
static void buildPath(char *out, int size, const char *fileName);
static void freeDrugs(void);
static void freeSales(void);
static int loadDrugs(void);
static int saveDrugs(void);
static int loadSales(void);
static int saveSales(void);
static void loadConfig(void);
static void saveConfig(void);
static void seedDemoData(void);
static void trimLine(char *s);
static void copyStr(char *dst, int size, const char *src);
static void expiryOf(const Drug *d, char *out, int size);
static int countDrugs(void);
static int totalStock(void);
static int matchName(const char *name, const char *key);
static void nextSaleNo(char *out, int size);
static int aggSales(int mode, SumItem **outArr);
static int cmpSumByQtyDesc(const void *a, const void *b);
static int cmpSumByAmountDesc(const void *a, const void *b);
static int cmpSumByKeyAsc(const void *a, const void *b);

/*====================== 图形界面：全局对象与常量 ====================*/
#define GUI_CLASS_MAIN  L"DrugSaleMainWnd"      /* 主窗口类名 */
#define GUI_CLASS_PAGE  L"DrugSalePageWnd"      /* 内容页子窗口类名 */
#define GUI_TITLE       L"药房销售管理系统 · 图形界面版"

#define PAGE_COUNT      9                        /* 内容页数量 */
#define WIN_W           1200                     /* 主窗口客户区宽度 */
#define WIN_H           716                      /* 主窗口客户区高度 */
#define NAV_W           186                      /* 左侧导航条宽度 */
#define HEADER_H        66                       /* 顶部标题栏高度 */
#define STATUS_H        26                       /* 底部状态栏高度 */
#define PAGE_X          (NAV_W + 12)             /* 内容页左上角 x */
#define PAGE_Y          (HEADER_H + 6)           /* 内容页左上角 y */
#define PAGE_W          (WIN_W - PAGE_X - 10)    /* 内容页宽度 */
#define PAGE_H          (WIN_H - PAGE_Y - STATUS_H - 8) /* 内容页高度 */

/* 导航项编号（与页面下标一致） */
#define ID_NAV          1000
/* 各页面控件编号基址：每页保留 100 个编号 */
#define IDB_ARCH        1100
#define IDB_ADD         1200
#define IDB_QUERY       1300
#define IDB_EDIT        1400
#define IDB_NEAR        1500
#define IDB_WARN        1600
#define IDB_SELL        1700
#define IDB_REPORT      1800
#define ID_LV_ARCH      (IDB_ARCH + 1)
#define ID_BTN_ARCH_SYNC (IDB_ARCH + 2)
#define ID_BTN_ARCH_SAVE (IDB_ARCH + 3)
#define ID_LBL_ARCH     (IDB_ARCH + 4)
#define ID_BTN_ARCH_ALL (IDB_ARCH + 5)
#define ID_LV_QRES      (IDB_QUERY + 1)
#define ID_CB_QMODE     (IDB_QUERY + 2)
#define ID_E_QKEY       (IDB_QUERY + 3)
#define ID_BTN_QGO      (IDB_QUERY + 4)
#define ID_BTN_QRESET   (IDB_QUERY + 5)
#define ID_LBL_QSUM     (IDB_QUERY + 6)
#define ID_LV_NEAR      (IDB_NEAR + 1)
#define ID_E_NEAR       (IDB_NEAR + 2)
#define ID_BTN_NEARGO   (IDB_NEAR + 3)
#define ID_LBL_NEARSUM  (IDB_NEAR + 4)
#define ID_LV_WARN      (IDB_WARN + 1)
#define ID_BTN_WARNGO   (IDB_WARN + 2)
#define ID_LBL_WARNSUM  (IDB_WARN + 3)
#define ID_E_SKEY       (IDB_SELL + 1)
#define ID_BTN_SFIND    (IDB_SELL + 2)
#define ID_LV_SCAND     (IDB_SELL + 3)
#define ID_E_SQTY       (IDB_SELL + 4)
#define ID_BTN_SSELL    (IDB_SELL + 5)
#define ID_LBL_SPICK    (IDB_SELL + 6)
#define ID_LBL_SAMT     (IDB_SELL + 7)
#define ID_ME_RECEIPT   (IDB_SELL + 8)
#define ID_LBL_SSTAT    (IDB_SELL + 9)
#define ID_CB_RMODE     (IDB_REPORT + 1)
#define ID_BTN_RGO      (IDB_REPORT + 2)
#define ID_BTN_REXPORT  (IDB_REPORT + 3)
#define ID_LV_RRES      (IDB_REPORT + 4)
#define ID_LBL_RSUM     (IDB_REPORT + 5)
#define ID_TV_REQ       (IDB_ARCH - 10)
#define ID_LV_OVCAT     (IDB_ARCH - 20)          /* 总览页：分类经营概览 */
#define ID_LV_OVRISK    (IDB_ARCH - 19)          /* 总览页：优先处理清单 */

/* 新增/修改页共用的表单控件编号（两页各有一套，用基址区分） */
#define F_NAME   0
#define F_CAT    1
#define F_SPEC   2
#define F_UNIT   3
#define F_PRICE  4
#define F_STOCK  5
#define F_LOW    6
#define F_DATE   7
#define F_MONTH  8
#define F_SHELF  9
#define F_COUNT  10
#define IDB_ADD_BASE  (IDB_ADD + 10)
#define IDB_EDIT_BASE (IDB_EDIT + 20)

/* 全局界面对象 */
static HINSTANCE g_hInst = NULL;               /* 应用实例句柄 */
static HWND  g_hMain = NULL;                   /* 主窗口句柄 */
static HWND  g_hNav = NULL;                    /* 左侧导航列表框 */
static HWND  g_hHeader = NULL;                 /* 顶部经营摘要文本 */
static HWND  g_hStatus = NULL;                 /* 底部状态栏文本 */
static HWND  g_hPage[PAGE_COUNT];              /* 各内容页窗口 */
static int   g_curPage = 0;                    /* 当前显示页下标 */

/* 各页面控件句柄 */
static HWND  hArchLv, hArchStat;                       /* 药品档案页 */
static HWND  hAddForm[F_COUNT], hAddCat;               /* 新增药品页表单 */
static HWND  hQueryMode, hQueryKey, hQueryLv, hQuerySum;/* 查询页 */
static HWND  hEditId, hEditForm[F_COUNT], hEditCat, hEditInfo; /* 修改/删除页 */
static Drug *g_editSel = NULL;                         /* 修改页当前定位到的药品 */
static HWND  hNearDays, hNearLv, hNearSum;             /* 临期页 */
static HWND  hWarnLv, hWarnSum;                        /* 预警页 */
static HWND  hSellKey, hSellCand, hSellQty, hSellPick,
             hSellAmt, hSellReceipt, hSellStat;        /* 销售页 */
static Drug *g_sellSel = NULL;                         /* 销售页选中的药品 */
static HWND  hRepMode, hRepLv, hRepSum;                /* 统计页 */
static HWND  hOvCatLv, hOvRiskLv, hOvHint;             /* 总览页：分类概览 / 风险清单 / 提示 */

/* 顶部摘要使用的统计量 */
static int    g_statKinds = 0;                          /* 药品种类数 */
static int    g_statStock = 0;                          /* 库存总量 */
static int    g_statWarn  = 0;                          /* 库存预警品种数 */
static int    g_statNear  = 0;                          /* 临期品种数 */
static int    g_statTimes = 0;                          /* 销售笔数 */
static long   g_statQty   = 0;                          /* 销售总数量 */
static double g_statAmt   = 0.0;                        /* 销售总金额 */
static int    g_testMode  = 0;                          /* 自动化联调模式：1 抑制弹窗 */

/* 字体与画刷 */
static HFONT  g_fontBase, g_fontBold, g_fontTitle, g_fontCard, g_fontSmall, g_fontMono;
static HBRUSH g_brPage, g_brWin, g_brNav;

/* 需要彩色文字的静态控件登记表（页面过程据此设置文字颜色） */
typedef struct ColorStatic {
    HWND     h;         /* 控件句柄 */
    COLORREF color;     /* 文字颜色 */
} ColorStatic;
static ColorStatic g_colors[80];                        /* 登记表 */
static int         g_colorCount = 0;                    /* 已登记数量 */

/*=========================== 界面函数原型 ==========================*/
static const WCHAR *W(const char *utf8);
static void  wcopy(const char *utf8, WCHAR *dst, int n);
static void  toU8(const WCHAR *w, char *dst, int n);
static const char *yuan(double v);
static const char *intStr(int v);
static void  colorStatic(HWND h, COLORREF c);
static HWND  mkLabel(HWND parent, int id, const char *u8, int x, int y, int w, int h, HFONT f, COLORREF c);
static HWND  mkEditBox(HWND parent, int id, const char *u8, int x, int y, int w, int h);
static HWND  mkMultiEdit(HWND parent, int id, const char *u8, int x, int y, int w, int h);
static HWND  mkButton(HWND parent, int id, const char *u8, int x, int y, int w, int h);
static HWND  mkCombo(HWND parent, int id, int x, int y, int w, int h);
static HWND  mkComboEdit(HWND parent, int id, int x, int y, int w);
static HWND  mkListView(HWND parent, int id, int x, int y, int w, int h);
static HWND  mkGroup(HWND parent, int id, const char *u8, int x, int y, int w, int h);
static void  lvColumns(HWND lv, const char **titles, const int *widths, int n);
static void  lvRow(HWND lv, const char **cols, int n);
static void  lvClear(HWND lv);
static int   lvSel(HWND lv);
static void  lvCell(HWND lv, int row, int col, char *out, int size);
static void  setStatus(const char *u8);
static void  setHeaderInfo(void);
static void  refreshAll(void);
static void  refreshOverview(void);
static void  fillArch(void);
static void  fillQuery(void);
static void  fillNear(void);
static void  fillWarn(void);
static void  fillReport(void);
static void  fillOverviewPanels(void);
static void  fillAddCat(void);
static void  resetAddForm(void);
static void  resetEditForm(void);
static void  showEditDrug(Drug *d);
static void  showPage(int idx);
static void  fillCand(const char *key);
static void  createPages(void);
static void  buildPage0(HWND p);
static void  buildPage1(HWND p);
static void  buildPage2(HWND p);
static void  buildPage3(HWND p);
static void  buildPage4(HWND p);
static void  buildPage5(HWND p);
static void  buildPage6(HWND p);
static void  buildPage7(HWND p);
static void  buildPage8(HWND p);
static void  onCommand(HWND hwnd, WORD id, WORD code, HWND ctl);
static void  onNotify(HWND hwnd, NMHDR *nh);
static void  paintOverview(HWND h);
static int   collectForm(HWND *form, HWND cat, Drug *out, char *err);
static void  fillForm(HWND *form, HWND cat, const Drug *d);
static void  saveAllAndRefresh(void);
static void  sellRefreshAmount(void);
static void  drawCard(HDC dc, int x, int y, int w, int h, const char *title,
                      const char *value, COLORREF accent);
static void  doSellConfirm(void);
static void  doExportReport(void);

/*=========================== 主窗口过程声明 ========================*/
static LRESULT CALLBACK MainProc(HWND, UINT, WPARAM, LPARAM);
static LRESULT CALLBACK PageProc(HWND, UINT, WPARAM, LPARAM);

/*=============================== 日期工具 ===========================*/

/**
 * 函数名称：isLeapYear
 * 功能描述：判断给定年份是否为闰年。
 * 参数说明：year —— 四位年份
 * 返回值  ：1 表示闰年，0 表示平年
 */
static int isLeapYear(int year)
{
    return (year % 4 == 0 && year % 100 != 0) || (year % 400 == 0);
}

/**
 * 函数名称：daysInMonth
 * 功能描述：求某年某月的天数，考虑闰年二月。
 * 参数说明：year —— 年份；month —— 月份（1~12）
 * 返回值  ：该月天数
 */
static int daysInMonth(int year, int month)
{
    static const int table[12] = { 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31 };
                                            /* 平年各月天数表 */
    if (month == 2 && isLeapYear(year)) {
        return 29;
    }
    if (month < 1 || month > 12) {
        return 30;
    }
    return table[month - 1];
}

/**
 * 函数名称：parseDate
 * 功能描述：把 "YYYY-MM-DD" 形式的字符串解析为年、月、日，并校验合法性。
 * 参数说明：text —— 日期字符串；y、m、d —— 输出参数，分别接收年、月、日
 * 返回值  ：1 表示解析成功且日期合法，0 表示失败
 */
static int parseDate(const char *text, int *y, int *m, int *d)
{
    int year = 0, month = 0, day = 0;       /* 临时存放年月日 */
    char tail = 0;                          /* 用于检查字符串是否恰好结束 */

    if (sscanf(text, "%4d-%2d-%2d%c", &year, &month, &day, &tail) != 3) {
        return 0;                           /* 格式不符 */
    }
    if (year < 1900 || year > 2100 || month < 1 || month > 12 ||
        day < 1 || day > daysInMonth(year, month)) {
        return 0;                           /* 日期越界 */
    }
    *y = year;
    *m = month;
    *d = day;
    return 1;
}

/**
 * 函数名称：addMonths
 * 功能描述：在给定日期上增加若干个月，得到失效日期（月末不足时取当月最后一天）。
 * 参数说明：date —— 起始日期 "YYYY-MM-DD"；months —— 增加的月数；
 *            out  —— 结果缓冲区，长度不小于 MAX_DATE
 * 返回值  ：无（结果写入 out）
 */
static void addMonths(const char *date, int months, char *out)
{
    int year = 0, month = 0, day = 0;       /* 起止日期的年、月、日 */
    int total;                              /* 换算后的总月数 */
    int lastDay;                            /* 目标月份的最后一天 */

    if (!parseDate(date, &year, &month, &day)) {
        strcpy(out, "0000-00-00");
        return;
    }
    total = year * 12 + (month - 1) + months;   /* 以“年*12+月”形式累加 */
    year = total / 12;
    month = total % 12 + 1;
    lastDay = daysInMonth(year, month);
    if (day > lastDay) {
        day = lastDay;
    }
    sprintf(out, "%04d-%02d-%02d", year, month, day);
}

/**
 * 函数名称：daysUntil
 * 功能描述：计算从今天到指定日期还有多少天（负值表示已经过期）。
 * 参数说明：date —— 目标日期 "YYYY-MM-DD"
 * 返回值  ：相差天数，日期非法时返回 0
 */
static int daysUntil(const char *date)
{
    int y = 0, m = 0, d = 0;                /* 目标日期 */
    struct tm tmExp = { 0 };                /* 目标日期的 tm 结构 */
    struct tm tmNow = { 0 };                /* 今天的 tm 结构 */
    time_t tExp;                            /* 目标日期的 time_t 值 */
    time_t tNow;                            /* 今天的 time_t 值 */
    double diffDays;                        /* 相差天数 */

    if (!parseDate(date, &y, &m, &d)) {
        return 0;
    }
    tmExp.tm_year = y - 1900;
    tmExp.tm_mon  = m - 1;
    tmExp.tm_mday = d;
    tmExp.tm_hour = 12;                     /* 取正午，避免夏令时误差 */
    tmExp.tm_isdst = -1;

    tNow = time(NULL);
    tmNow = *localtime(&tNow);
    tmNow.tm_hour = 12;
    tmNow.tm_min  = 0;
    tmNow.tm_sec  = 0;
    tmNow.tm_isdst = -1;

    tExp = mktime(&tmExp);
    tNow = mktime(&tmNow);
    if (tExp == (time_t)-1 || tNow == (time_t)-1) {
        return 0;
    }
    diffDays = difftime(tExp, tNow) / 86400.0;  /* 秒差换算为天 */
    return (int)floor(diffDays + 0.5);
}

/**
 * 函数名称：todayString
 * 功能描述：取系统当前日期，格式化为 "YYYY-MM-DD"。
 * 参数说明：buf —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void todayString(char *buf, int size)
{
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解为年月日 */
    snprintf(buf, size, "%04d-%02d-%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday);
}

/**
 * 函数名称：nowString
 * 功能描述：取系统当前时间，格式化为 "YYYY-MM-DD HH:MM"。
 * 参数说明：buf —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void nowString(char *buf, int size)
{
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解为年月日时分 */
    snprintf(buf, size, "%04d-%02d-%02d %02d:%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday,
             tmv->tm_hour, tmv->tm_min);
}

/*=============================== 文件操作 ===========================*/

/**
 * 函数名称：initDataDir
 * 功能描述：确定数据文件所在目录。Windows 下取可执行文件所在目录，
 *           保证无论从何处启动程序都能找到数据文件；
 *           其他平台取当前工作目录。
 * 参数说明：无
 * 返回值  ：无
 */
static void ansiToUtf8(const char *src, char *dst, int size)
{
#ifdef _WIN32
    wchar_t wbuf[MAX_PATHBUF * 2];          /* 宽字符中间缓冲 */

    if (MultiByteToWideChar(CP_ACP, 0, src, -1, wbuf, MAX_PATHBUF * 2) > 0 &&
        WideCharToMultiByte(CP_UTF8, 0, wbuf, -1, dst, size, NULL, NULL) > 0) {
        return;                             /* 转换成功 */
    }
#endif
    copyStr(dst, size, src);                /* 非 Windows 或转换失败时原样复制 */
}

static void utf8ToAnsi(const char *src, char *dst, int size)
{
#ifdef _WIN32
    wchar_t wbuf[MAX_PATHBUF * 2];          /* 宽字符中间缓冲 */

    if (MultiByteToWideChar(CP_UTF8, 0, src, -1, wbuf, MAX_PATHBUF * 2) > 0 &&
        WideCharToMultiByte(CP_ACP, 0, wbuf, -1, dst, size, NULL, NULL) > 0) {
        return;                             /* 转换成功 */
    }
#endif
    copyStr(dst, size, src);                /* 非 Windows 或转换失败时原样复制 */
}

static void initDataDir(void)
{
#ifdef _WIN32
    char exePath[MAX_PATHBUF];              /* 可执行文件全路径 */
    DWORD len = GetModuleFileNameA(NULL, exePath, (DWORD)sizeof(exePath));
    if (len > 0 && len < sizeof(exePath)) {
        char *pos = strrchr(exePath, '\\');  /* 最后一个反斜杠位置 */
        if (pos != NULL) {
            *pos = '\0';
            strncpy(g_dataDir, exePath, sizeof(g_dataDir) - 1);
            g_dataDir[sizeof(g_dataDir) - 1] = '\0';
            ansiToUtf8(g_dataDir, g_dataDirShow, sizeof(g_dataDirShow));
            return;
        }
    }
#endif
    strcpy(g_dataDir, ".");                 /* 兜底：使用当前目录 */
    strcpy(g_dataDirShow, ".");
}

/**
 * 函数名称：buildPath
 * 功能描述：把数据目录与文件名拼接成完整路径。
 * 参数说明：out —— 结果缓冲区；size —— 缓冲区大小；fileName —— 文件名
 * 返回值  ：无
 */
static void buildPath(char *out, int size, const char *fileName)
{
#ifdef _WIN32
    snprintf(out, size, "%s\\%s", g_dataDir, fileName);
#else
    snprintf(out, size, "%s/%s", g_dataDir, fileName);
#endif
}

/**
 * 函数名称：freeDrugs
 * 功能描述：释放药品链表全部结点。
 * 参数说明：无
 * 返回值  ：无
 */
static void freeDrugs(void)
{
    Drug *p = g_drugHead;                   /* 当前待释放结点 */
    while (p != NULL) {
        Drug *next = p->next;               /* 先保存后继指针 */
        free(p);
        p = next;
    }
    g_drugHead = NULL;
}

/**
 * 函数名称：freeSales
 * 功能描述：释放销售流水链表全部结点。
 * 参数说明：无
 * 返回值  ：无
 */
static void freeSales(void)
{
    SaleRecord *p = g_saleHead;             /* 当前待释放结点 */
    while (p != NULL) {
        SaleRecord *next = p->next;         /* 先保存后继指针 */
        free(p);
        p = next;
    }
    g_saleHead = NULL;
}

/**
 * 函数名称：loadDrugs
 * 功能描述：从 drugs.txt 读入全部药品记录，建立药品链表。
 *           文件为“竖线分隔”的文本格式，以 # 开头的行为注释。
 * 参数说明：无
 * 返回值  ：读入的记录条数；文件不存在返回 -1
 */
static int loadDrugs(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */
    Drug *tail = NULL;                      /* 链表尾指针，用于尾插法 */
    int count = 0;                          /* 已读入的记录数 */

    freeDrugs();
    buildPath(path, sizeof(path), FILE_DRUG);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return -1;                          /* 首次运行，文件尚不存在 */
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        char *tok[12];                      /* 拆分后的 12 个字段 */
        int n = 0;                          /* 实际字段个数 */
        Drug *d = NULL;                     /* 新建结点 */
        char *p = NULL;                     /* strtok 游标 */

        trimLine(line);
        if (line[0] == '\0' || line[0] == '#') {
            continue;                       /* 跳过空行与注释行 */
        }
        p = strtok(line, "|");
        while (p != NULL && n < 12) {
            tok[n++] = p;
            p = strtok(NULL, "|");
        }
        if (n < 12) {
            continue;                       /* 字段不全的记录直接丢弃 */
        }
        d = (Drug *)calloc(1, sizeof(Drug));
        if (d == NULL) {
            break;                          /* 内存不足，停止读入 */
        }
        d->id = atoi(tok[0]);
        copyStr(d->name, sizeof(d->name), tok[1]);
        copyStr(d->category, sizeof(d->category), tok[2]);
        copyStr(d->spec, sizeof(d->spec), tok[3]);
        copyStr(d->unit, sizeof(d->unit), tok[4]);
        d->price = atof(tok[5]);
        d->stock = atoi(tok[6]);
        d->sold = atoi(tok[7]);
        d->lowLimit = atoi(tok[8]);
        copyStr(d->produceDate, sizeof(d->produceDate), tok[9]);
        d->validMonths = atoi(tok[10]);
        copyStr(d->shelf, sizeof(d->shelf), tok[11]);

        if (d->id >= g_seqId) {
            g_seqId = d->id + 1;            /* 维护编号计数器 */
        }
        if (g_drugHead == NULL) {
            g_drugHead = d;
        } else {
            tail->next = d;
        }
        tail = d;
        count++;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：saveDrugs
 * 功能描述：把药品链表全部写入 drugs.txt，先写文件头注释再写记录。
 * 参数说明：无
 * 返回值  ：成功写入的记录条数；文件无法打开返回 -1
 */
static int saveDrugs(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int count = 0;                          /* 已写出的记录数 */

    buildPath(path, sizeof(path), FILE_DRUG);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return -1;
    }
    fprintf(fp, "# 药房销售管理系统 药品档案文件\n");
    fprintf(fp, "# 字段：编号|名称|分类|规格|单位|单价|库存|累计销量|库存下限|生产日期|有效期月数|货位\n");
    while (p != NULL) {
        fprintf(fp, "%d|%s|%s|%s|%s|%.2f|%d|%d|%d|%s|%d|%s\n",
                p->id, p->name, p->category, p->spec, p->unit, p->price,
                p->stock, p->sold, p->lowLimit, p->produceDate,
                p->validMonths, p->shelf);
        count++;
        p = p->next;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：loadSales
 * 功能描述：从 sales.txt 读入销售流水，按时间顺序建立链表（尾插法）。
 * 参数说明：无
 * 返回值  ：读入的记录条数；文件不存在返回 -1
 */
static int loadSales(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */
    SaleRecord *tail = NULL;                /* 链表尾指针 */
    int count = 0;                          /* 已读入的记录数 */

    freeSales();
    buildPath(path, sizeof(path), FILE_SALE);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return -1;
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        char *tok[5];                       /* 拆分后的 5 个字段 */
        int n = 0;                          /* 实际字段个数 */
        SaleRecord *r = NULL;               /* 新建结点 */
        char *p = NULL;                     /* strtok 游标 */

        trimLine(line);
        if (line[0] == '\0' || line[0] == '#') {
            continue;
        }
        p = strtok(line, "|");
        while (p != NULL && n < 5) {
            tok[n++] = p;
            p = strtok(NULL, "|");
        }
        if (n < 5) {
            continue;
        }
        r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
        if (r == NULL) {
            break;
        }
        copyStr(r->drugName, sizeof(r->drugName), tok[0]);
        copyStr(r->category, sizeof(r->category), tok[1]);
        r->qty = atoi(tok[2]);
        r->amount = atof(tok[3]);
        copyStr(r->dateTime, sizeof(r->dateTime), tok[4]);
        if (g_saleHead == NULL) {
            g_saleHead = r;
        } else {
            tail->next = r;
        }
        tail = r;
        count++;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：saveSales
 * 功能描述：把销售流水链表全部写入 sales.txt。
 * 参数说明：无
 * 返回值  ：成功写出的记录条数；文件无法打开返回 -1
 */
static int saveSales(void)
{
    char path[MAX_PATHBUF];                 /* 数据文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */
    SaleRecord *p = g_saleHead;             /* 遍历指针 */
    int count = 0;                          /* 已写出的记录数 */

    buildPath(path, sizeof(path), FILE_SALE);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return -1;
    }
    fprintf(fp, "# 药房销售管理系统 销售流水文件\n");
    fprintf(fp, "# 字段：药品名称|分类|数量|金额|销售时间\n");
    while (p != NULL) {
        fprintf(fp, "%s|%s|%d|%.2f|%s\n",
                p->drugName, p->category, p->qty, p->amount, p->dateTime);
        count++;
        p = p->next;
    }
    fclose(fp);
    return count;
}

/**
 * 函数名称：loadConfig
 * 功能描述：读取 config.txt 中的系统参数（临期预警天数）。
 * 参数说明：无
 * 返回值  ：无
 */
static void loadConfig(void)
{
    char path[MAX_PATHBUF];                 /* 配置文件全路径 */
    char line[MAX_LINE];                    /* 单行缓冲 */
    FILE *fp = NULL;                        /* 文件指针 */

    buildPath(path, sizeof(path), FILE_CFG);
    fp = fopen(path, "r");
    if (fp == NULL) {
        return;                             /* 没有配置文件时使用默认值 */
    }
    while (fgets(line, sizeof(line), fp) != NULL) {
        int v = 0;                          /* 解析出的整数参数 */
        if (sscanf(line, "nearDays=%d", &v) == 1 && v >= 1 && v <= 3650) {
            g_nearDays = v;
        }
    }
    fclose(fp);
}

/**
 * 函数名称：saveConfig
 * 功能描述：把系统参数写入 config.txt。
 * 参数说明：无
 * 返回值  ：无
 */
static void saveConfig(void)
{
    char path[MAX_PATHBUF];                 /* 配置文件全路径 */
    FILE *fp = NULL;                        /* 文件指针 */

    buildPath(path, sizeof(path), FILE_CFG);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return;
    }
    fprintf(fp, "# 药房销售管理系统 参数文件\n");
    fprintf(fp, "nearDays=%d\n", g_nearDays);
    fclose(fp);
}

/**
 * 函数名称：seedDemoData
 * 功能描述：首次运行（无数据文件）时生成一批贴近真实药房的示例数据，
 *           并生成近半年的模拟销售流水，便于演示统计功能。
 * 参数说明：无
 * 返回值  ：无
 */
static void seedDemoData(void)
{
    /* 示例药品表：名称、分类、规格、单位、单价、库存、销量、下限、
       生产日期（相对今天的天数差，负值表示多少天前）、有效期月数、货位 */
    static const struct {
        const char *name;       /* 药品名称 */
        const char *cate;       /* 功能分类 */
        const char *spec;       /* 规格 */
        const char *unit;       /* 单位 */
        double price;           /* 单价 */
        int stock;              /* 库存量 */
        int sold;               /* 累计销量 */
        int low;                /* 库存下限 */
        int ageDays;            /* 距今天数（生产日期） */
        int months;             /* 有效期月数 */
        const char *shelf;      /* 货位 */
    } demo[] = {
        { "感冒灵颗粒",       "感冒用药", "10g*9袋",     "盒", 12.50,  86, 214, 20,  120, 24, "A-01-1" },
        { "连花清瘟胶囊",     "感冒用药", "0.35g*24粒",  "盒", 23.80,  52, 168, 15,  200, 30, "A-01-2" },
        { "板蓝根颗粒",       "感冒用药", "10g*20袋",    "盒", 16.50,  64,  97, 20,  300, 24, "A-01-3" },
        { "阿莫西林胶囊",     "抗生素",   "0.25g*24粒",  "盒", 15.60,  40, 132, 15,  150, 24, "B-02-1" },
        { "头孢克肟分散片",   "抗生素",   "0.1g*12片",   "盒", 32.00,  28,  76, 10,  170, 24, "B-02-2" },
        { "阿奇霉素分散片",   "抗生素",   "0.25g*6片",   "盒", 26.40,  18,  43,  8,  722, 24, "B-02-3" },
        { "奥美拉唑肠溶胶囊", "消化系统", "20mg*14粒",   "盒", 18.90,  66, 158, 15,  100, 36, "C-03-1" },
        { "蒙脱石散",         "消化系统", "3g*10袋",     "盒", 21.50,  35,  88, 12,  210, 36, "C-03-2" },
        { "健胃消食片",       "消化系统", "0.8g*32片",   "盒",  9.80,  92, 205, 25,  685, 24, "C-03-3" },
        { "阿托伐他汀钙片",   "心血管",   "20mg*7片",    "盒", 29.90,  24,  61, 10,  130, 24, "D-04-1" },
        { "苯磺酸氨氯地平片", "心血管",   "5mg*7片",     "盒", 16.80,  31,  74, 10,  190, 36, "D-04-2" },
        { "阿司匹林肠溶片",   "心血管",   "100mg*30片",  "盒", 13.20,  47, 119, 15,  260, 36, "D-04-3" },
        { "维生素C片",        "维生素",   "100mg*100片", "瓶",  8.50, 120, 310, 30,  640, 24, "E-05-1" },
        { "复合维生素B片",    "维生素",   "100片",       "瓶",  9.80,  74, 143, 20,  410, 24, "E-05-2" },
        { "维生素AD滴剂",     "维生素",   "30粒",        "盒", 15.00,  16,  35,  8,  520, 18, "E-05-3" },
        { "布洛芬缓释胶囊",   "止痛消炎", "0.3g*20粒",   "盒", 17.20,  58, 176, 15,  140, 24, "F-06-1" },
        { "对乙酰氨基酚片",   "止痛消炎", "0.5g*10片",   "盒",  6.80,  95, 232, 20,  280, 36, "F-06-2" },
        { "双氯芬酸钠凝胶",   "止痛消炎", "20g",         "支", 22.60,  12,  28,  6,  600, 24, "F-06-3" },
        { "复方甘草片",       "呼吸系统", "100片",       "瓶",  7.50,  43, 121, 15,  220, 36, "G-07-1" },
        { "盐酸氨溴索口服液", "呼吸系统", "100ml",       "瓶", 25.00,  26,  69, 10,  748, 24, "G-07-2" },
        { "布地奈德鼻喷雾剂", "呼吸系统", "64ug*120喷",  "支", 58.00,   9,  22,  5,  365, 24, "G-07-3" },
        { "小儿感冒颗粒",     "儿科用药", "12g*10袋",    "盒", 14.00,  38,  91, 12,  150, 24, "H-08-1" },
        { "小儿氨酚黄那敏",   "儿科用药", "6g*10袋",     "盒", 11.60,  22,  54, 10,  580, 24, "H-08-2" },
        { "炉甘石洗剂",       "皮肤外用", "100ml",       "瓶",  9.90,  54, 112, 15,  310, 36, "I-09-1" },
        { "云南白药气雾剂",   "皮肤外用", "85g",         "瓶", 38.00,  17,  48,  8,  260, 36, "I-09-2" },
        { "藿香正气水",       "中成药",   "10ml*10支",   "盒", 12.00,  61, 187, 20,  558, 24, "J-10-1" },
        { "六味地黄丸",       "中成药",   "360丸",       "瓶", 19.80,  29,  63, 10,  400, 36, "J-10-2" },
        { "复方丹参滴丸",     "中成药",   "27g",         "瓶", 27.50,  21,  57, 10,  340, 36, "J-10-3" }
    };
    const int total = (int)(sizeof(demo) / sizeof(demo[0])); /* 示例药品条数 */
    char today[MAX_DATE];                   /* 今天的日期字符串 */
    int nowY = 0, nowM = 0, nowD = 0;       /* 今天日期的年月日 */
    int i;                                  /* 循环计数器 */
    Drug *tail = NULL;                      /* 链表尾指针 */

    freeDrugs();
    g_seqId = 1;
    todayString(today, sizeof(today));
    parseDate(today, &nowY, &nowM, &nowD);

    for (i = 0; i < total; i++) {
        Drug *d = (Drug *)calloc(1, sizeof(Drug));  /* 新建药品结点 */
        time_t t;                           /* 生产日期对应的时间戳 */
        struct tm tmv;                      /* 生产日期的 tm 结构 */

        if (d == NULL) {
            break;
        }
        d->id = g_seqId++;
        copyStr(d->name, sizeof(d->name), demo[i].name);
        copyStr(d->category, sizeof(d->category), demo[i].cate);
        copyStr(d->spec, sizeof(d->spec), demo[i].spec);
        copyStr(d->unit, sizeof(d->unit), demo[i].unit);
        d->price = demo[i].price;
        d->stock = demo[i].stock;
        d->sold = demo[i].sold;
        d->lowLimit = demo[i].low;
        d->validMonths = demo[i].months;
        copyStr(d->shelf, sizeof(d->shelf), demo[i].shelf);

        memset(&tmv, 0, sizeof(tmv));
        tmv.tm_year = nowY - 1900;
        tmv.tm_mon  = nowM - 1;
        tmv.tm_mday = nowD;
        tmv.tm_hour = 12;
        tmv.tm_isdst = -1;
        t = mktime(&tmv);
        t -= (time_t)demo[i].ageDays * 86400;   /* 往前推 ageDays 天作为生产日期 */
        {
            struct tm *pd = localtime(&t);      /* 分解生产日期 */
            snprintf(d->produceDate, sizeof(d->produceDate), "%04d-%02d-%02d",
                     pd->tm_year + 1900, pd->tm_mon + 1, pd->tm_mday);
        }

        if (g_drugHead == NULL) {
            g_drugHead = d;
        } else {
            tail->next = d;
        }
        tail = d;
    }

    /* 生成近 6 个月的模拟销售流水，让统计报表有数据可看 */
    {
        int monthBack;                      /* 往前推的月数 */
        int rec;                            /* 每月的记录条数 */
        srand(20260101);                    /* 固定随机种子，保证示例数据可复现 */
        for (monthBack = 5; monthBack >= 0; monthBack--) {
            for (rec = 0; rec < 22; rec++) {
                int idx = rand() % total;   /* 随机挑选一种药品 */
                int qty = 1 + rand() % 6;   /* 本次购买数量 1~6 */
                SaleRecord *r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
                struct tm stm;              /* 销售时间结构 */
                struct tm base;             /* 基准时间（今天） */
                time_t tBase;               /* 基准时间戳 */
                time_t tSale;               /* 销售时间戳 */

                if (r == NULL) {
                    break;
                }
                copyStr(r->drugName, sizeof(r->drugName), demo[idx].name);
                copyStr(r->category, sizeof(r->category), demo[idx].cate);
                r->qty = qty;
                r->amount = demo[idx].price * qty;

                tBase = time(NULL);
                base = *localtime(&tBase);
                stm = base;
                stm.tm_mon  = base.tm_mon - monthBack;
                stm.tm_mday = 1 + rand() % 27;
                stm.tm_hour = 8 + rand() % 12;
                stm.tm_min  = rand() % 60;
                stm.tm_isdst = -1;
                tSale = mktime(&stm);
                {
                    struct tm *st = localtime(&tSale);   /* 分解销售时间 */
                    snprintf(r->dateTime, sizeof(r->dateTime), "%04d-%02d-%02d %02d:%02d",
                             st->tm_year + 1900, st->tm_mon + 1, st->tm_mday,
                             st->tm_hour, st->tm_min);
                }

                if (g_saleHead == NULL) {
                    g_saleHead = r;
                } else {
                    SaleRecord *q = g_saleHead;          /* 遍历指针 */
                    while (q->next != NULL) {
                        q = q->next;
                    }
                    q->next = r;
                }
            }
        }
    }
}

/*=============================== 通用小工具 =========================*/

/**
 * 函数名称：trimLine
 * 功能描述：去掉字符串末尾的换行符、回车符与空白字符（就地修改）。
 * 参数说明：s —— 待处理的字符串
 * 返回值  ：无
 */
static void trimLine(char *s)
{
    int len = (int)strlen(s);               /* 当前长度 */
    while (len > 0 && (s[len - 1] == '\n' || s[len - 1] == '\r' ||
                       s[len - 1] == ' '  || s[len - 1] == '\t')) {
        s[--len] = '\0';
    }
}

/**
 * 函数名称：copyStr
 * 功能描述：带长度限制的字符串复制，保证目标缓冲区以 '\0' 结尾。
 * 参数说明：dst —— 目标缓冲区；size —— 缓冲区大小；src —— 源字符串
 * 返回值  ：无
 */
static void copyStr(char *dst, int size, const char *src)
{
    if (size <= 0) {
        return;
    }
    strncpy(dst, src, (size_t)(size - 1));
    dst[size - 1] = '\0';
}

/**
 * 函数名称：expiryOf
 * 功能描述：根据生产日期与有效期月数推算失效日期。
 * 参数说明：d —— 药品结点；out —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void expiryOf(const Drug *d, char *out, int size)
{
    char tmp[MAX_DATE];                     /* 失效日期临时缓冲 */
    addMonths(d->produceDate, d->validMonths, tmp);
    copyStr(out, size, tmp);
}

/*=============================== 药品基础操作 =======================*/

/**
 * 函数名称：findDrugById
 * 功能描述：按编号在药品链表中查找药品。
 * 参数说明：id —— 药品编号
 * 返回值  ：找到返回结点指针，否则返回 NULL
 */
static Drug *findDrugById(int id)
{
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        if (p->id == id) {
            return p;
        }
        p = p->next;
    }
    return NULL;
}

/**
 * 函数名称：countDrugs
 * 功能描述：统计当前药品种类数。
 * 参数说明：无
 * 返回值  ：药品链表的结点个数
 */
static int countDrugs(void)
{
    int n = 0;                              /* 计数器 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        n++;
        p = p->next;
    }
    return n;
}

/**
 * 函数名称：totalStock
 * 功能描述：统计所有药品的库存总量。
 * 参数说明：无
 * 返回值  ：库存合计
 */
static int totalStock(void)
{
    int sum = 0;                            /* 库存合计 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    while (p != NULL) {
        sum += p->stock;
        p = p->next;
    }
    return sum;
}

/**
 * 函数名称：matchName
 * 功能描述：判断药品名称是否包含关键字（支持中文子串模糊匹配）。
 * 参数说明：name —— 药品名称；key —— 用户输入的关键字
 * 返回值  ：1 表示匹配，0 表示不匹配
 */
static int matchName(const char *name, const char *key)
{
    return strstr(name, key) != NULL;
}

/**
 * 函数名称：nextSaleNo
 * 功能描述：生成销售单号，格式 S + 年月日时分秒 + 两位流水号。
 * 参数说明：out —— 结果缓冲区；size —— 缓冲区大小
 * 返回值  ：无
 */
static void nextSaleNo(char *out, int size)
{
    static int seq = 0;                     /* 当日流水号 */
    time_t now = time(NULL);                /* 当前时间 */
    struct tm *tmv = localtime(&now);       /* 分解时间 */
    seq++;
    snprintf(out, size, "S%04d%02d%02d%02d%02d%02d-%02d",
             tmv->tm_year + 1900, tmv->tm_mon + 1, tmv->tm_mday,
             tmv->tm_hour, tmv->tm_min, tmv->tm_sec, seq % 100);
}

/**
 * 函数名称：aggSales
 * 功能描述：把销售流水按指定维度聚合成 SumItem 数组，供各报表复用。
 * 参数说明：mode   —— 聚合维度：1 按分类，2 按药品名称，3 按月份
 *            outArr —— 输出参数，返回 malloc 得到的数组首地址（调用者负责 free）
 * 返回值  ：聚合得到的元素个数，0 表示无数据
 */
static int aggSales(int mode, SumItem **outArr)
{
    SumItem *arr = NULL;                    /* 聚合结果数组 */
    int n = 0;                              /* 元素个数 */
    int cap = 0;                            /* 数组容量 */
    SaleRecord *r = NULL;                   /* 流水遍历指针 */

    for (r = g_saleHead; r != NULL; r = r->next) {
        char key[MAX_NAME];                 /* 本条流水对应的聚合关键字 */
        int idx = -1;                       /* 已存在元素的下标，-1 表示未找到 */
        int i;                              /* 循环计数器 */

        if (mode == 3) {                    /* 按月份：取 "YYYY-MM" 共 7 个字符 */
            strncpy(key, r->dateTime, 7);
            key[7] = '\0';
        } else if (mode == 2) {             /* 按药品名称 */
            copyStr(key, sizeof(key), r->drugName);
        } else {                            /* 按功能分类 */
            copyStr(key, sizeof(key), r->category);
        }

        for (i = 0; i < n; i++) {
            if (strcmp(arr[i].key, key) == 0) {
                idx = i;
                break;
            }
        }
        if (idx < 0) {                      /* 出现新的关键字，追加一个元素 */
            if (n >= cap) {
                int newCap = (cap == 0) ? 16 : cap * 2;     /* 扩容后的容量 */
                SumItem *tmp = (SumItem *)realloc(arr,
                                        (size_t)newCap * sizeof(SumItem));
                if (tmp == NULL) {
                    *outArr = arr;
                    return n;
                }
                arr = tmp;
                cap = newCap;
            }
            idx = n++;
            memset(&arr[idx], 0, sizeof(SumItem));
            copyStr(arr[idx].key, sizeof(arr[idx].key), key);
        }
        arr[idx].qty    += r->qty;          /* 累加数量 */
        arr[idx].amount += r->amount;       /* 累加金额 */
        arr[idx].times  += 1;               /* 累加笔数 */
    }
    *outArr = arr;
    return n;
}

/**
 * 函数名称：cmpSumByQtyDesc
 * 功能描述：qsort 比较函数，按合计销量从大到小排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpSumByQtyDesc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    return pb->qty - pa->qty;
}

/**
 * 函数名称：cmpSumByAmountDesc
 * 功能描述：qsort 比较函数，按合计金额从大到小排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：负数表示 a 排在 b 前面
 */
static int cmpSumByAmountDesc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    if (pa->amount < pb->amount) return 1;
    if (pa->amount > pb->amount) return -1;
    return 0;
}

/**
 * 函数名称：cmpSumByKeyAsc
 * 功能描述：qsort 比较函数，按关键字（月份字符串）升序排序。
 * 参数说明：a、b —— 指向 SumItem 的指针
 * 返回值  ：strcmp 的结果
 */
static int cmpSumByKeyAsc(const void *a, const void *b)
{
    const SumItem *pa = (const SumItem *)a; /* 左侧元素 */
    const SumItem *pb = (const SumItem *)b; /* 右侧元素 */
    return strcmp(pa->key, pb->key);
}

/*======================= 第一部分：界面通用工具 =====================*/

/**
 * 函数名称：W
 * 功能描述：把 UTF-8 字符串转换为宽字符串，供 Win32 宽字符 API 使用。
 *           内部使用 16 个环形缓冲区，便于在同一次调用里传入多个字符串。
 * 参数说明：utf8 —— UTF-8 字符串
 * 返回值  ：指向宽字符串缓冲区的指针
 */
static const WCHAR *W(const char *utf8)
{
    static WCHAR ring[16][1024];            /* 环形缓冲区 */
    static int   idx = 0;                   /* 当前使用的缓冲区下标 */
    WCHAR *buf = ring[idx];                 /* 本次使用的缓冲区 */
    idx = (idx + 1) % 16;
    if (utf8 == NULL) {
        buf[0] = L'\0';
        return buf;
    }
    wcopy(utf8, buf, 1024);
    return buf;
}

/* 函数名称：wcopy
 * 功能描述：UTF-8 转宽字符并复制到目标缓冲区（带长度保护）。
 * 参数说明：utf8 —— 源字符串；dst —— 目标宽字符缓冲区；n —— 目标容量（字符数）
 * 返回值  ：无 */
static void wcopy(const char *utf8, WCHAR *dst, int n)
{
    int len = 0;                            /* 转换后的字符数 */
    if (n <= 0) {
        return;
    }
    dst[0] = L'\0';
    if (utf8 == NULL) {
        return;
    }
    len = MultiByteToWideChar(CP_UTF8, 0, utf8, -1, dst, n - 1);
    if (len <= 0) {
        len = MultiByteToWideChar(CP_ACP, 0, utf8, -1, dst, n - 1);
    }
    if (len < 0) {
        len = 0;
    }
    dst[len] = L'\0';
}

/* 函数名称：toU8
 * 功能描述：宽字符串转 UTF-8，用于读取界面输入后交给数据层处理。
 * 参数说明：w —— 宽字符串；dst —— 目标缓冲区；n —— 目标容量（字节数）
 * 返回值  ：无 */
static void toU8(const WCHAR *w, char *dst, int n)
{
    int len = 0;                            /* 转换后的字节数 */
    if (n <= 0) {
        return;
    }
    dst[0] = '\0';
    if (w == NULL) {
        return;
    }
    len = WideCharToMultiByte(CP_UTF8, 0, w, -1, dst, n - 1, NULL, NULL);
    if (len <= 0) {
        len = WideCharToMultiByte(CP_ACP, 0, w, -1, dst, n - 1, NULL, NULL);
    }
    if (len < 0) {
        len = 0;
    }
    dst[len] = '\0';
}

/* 函数名称：yuan
 * 功能描述：把金额格式化为带千位分隔的两位小数字符串（环形缓冲，便于一次拼多段）。
 * 参数说明：v —— 金额
 * 返回值  ：指向静态缓冲区的字符串 */
static const char *yuan(double v)
{
    static char ring[10][40];               /* 环形缓冲区 */
    static int  idx = 0;                    /* 当前缓冲区下标 */
    char raw[40];                           /* 定点格式的原始串 */
    char *buf = ring[idx];                  /* 本次输出缓冲区 */
    int  len, i, out = 0, intLen, head;
    idx = (idx + 1) % 10;
    snprintf(raw, sizeof(raw), "%.2f", v);
    len = (int)strlen(raw);
    head = len;                             /* 小数点位置 */
    for (i = 0; i < len; i++) {
        if (raw[i] == '.') {
            head = i;
            break;
        }
    }
    intLen = head;                          /* 整数部分长度 */
    for (i = 0; i < intLen; i++) {
        buf[out++] = raw[i];
        if ((intLen - 1 - i) % 3 == 0 && i != intLen - 1) {
            buf[out++] = ',';
        }
    }
    for (i = head; i < len && out < 38; i++) {
        buf[out++] = raw[i];
    }
    buf[out] = '\0';
    return buf;
}

/* 函数名称：intStr
 * 功能描述：把整数转成字符串（环形缓冲）。
 * 参数说明：v —— 整数
 * 返回值  ：指向静态缓冲区的字符串 */
static const char *intStr(int v)
{
    static char ring[10][24];               /* 环形缓冲区 */
    static int  idx = 0;                    /* 当前缓冲区下标 */
    char *buf = ring[idx];
    idx = (idx + 1) % 10;
    snprintf(buf, 24, "%d", v);
    return buf;
}

/* 函数名称：colorStatic
 * 功能描述：登记一个静态控件的文字颜色，供页面窗口过程 WM_CTLCOLORSTATIC 使用。
 * 参数说明：h —— 控件句柄；c —— 文字颜色
 * 返回值  ：无 */
static void colorStatic(HWND h, COLORREF c)
{
    int i;                                  /* 循环计数器 */
    if (h == NULL) {
        return;
    }
    for (i = 0; i < g_colorCount; i++) {
        if (g_colors[i].h == h) {
            g_colors[i].color = c;
            return;
        }
    }
    if (g_colorCount < (int)(sizeof(g_colors) / sizeof(g_colors[0]))) {
        g_colors[g_colorCount].h = h;
        g_colors[g_colorCount].color = c;
        g_colorCount++;
    }
}

/* 函数名称：mkLabel
 * 功能描述：创建静态文本控件。
 * 参数说明：parent —— 父窗口；id —— 控件编号；u8 —— 文本（UTF-8）；
 *            x、y、w、h —— 位置与尺寸；f —— 字体；c —— 文字颜色
 * 返回值  ：控件句柄 */
static HWND mkLabel(HWND parent, int id, const char *u8, int x, int y, int w, int h,
                    HFONT f, COLORREF c)
{
    HWND hwnd = CreateWindowExW(0, L"STATIC", W(u8),
                                WS_CHILD | WS_VISIBLE | SS_LEFT | SS_NOPREFIX,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)(f != NULL ? f : g_fontBase), TRUE);
        colorStatic(hwnd, c);
    }
    return hwnd;
}

/* 函数名称：mkEditBox
 * 功能描述：创建单行输入框。
 * 参数说明：parent —— 父窗口；id —— 控件编号；u8 —— 初始文本；
 *            x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkEditBox(HWND parent, int id, const char *u8, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(WS_EX_CLIENTEDGE, L"EDIT", W(u8),
                                WS_CHILD | WS_VISIBLE | WS_TABSTOP | ES_AUTOHSCROLL,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
        SendMessageW(hwnd, EM_SETMARGINS, EC_LEFTMARGIN | EC_RIGHTMARGIN, MAKELPARAM(4, 4));
    }
    return hwnd;
}

/* 函数名称：mkMultiEdit
 * 功能描述：创建只读多行文本框（用于显示销售小票）。
 * 参数说明：parent —— 父窗口；id —— 控件编号；u8 —— 初始文本；
 *            x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkMultiEdit(HWND parent, int id, const char *u8, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(WS_EX_CLIENTEDGE, L"EDIT", W(u8),
                                WS_CHILD | WS_VISIBLE | WS_VSCROLL | ES_MULTILINE |
                                ES_AUTOVSCROLL | ES_READONLY,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontMono, TRUE);
    }
    return hwnd;
}

/* 函数名称：mkButton
 * 功能描述：创建按钮控件。
 * 参数说明：parent —— 父窗口；id —— 控件编号；u8 —— 按钮文字；
 *            x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkButton(HWND parent, int id, const char *u8, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(0, L"BUTTON", W(u8),
                                WS_CHILD | WS_VISIBLE | WS_TABSTOP | BS_PUSHBUTTON,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
    }
    return hwnd;
}

/* 函数名称：mkCombo
 * 功能描述：创建下拉列表控件（只读下拉框）。
 * 参数说明：parent —— 父窗口；id —— 控件编号；x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkCombo(HWND parent, int id, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(0, L"COMBOBOX", L"",
                                WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_VSCROLL |
                                CBS_DROPDOWNLIST,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
    }
    return hwnd;
}

/* 函数名称：mkListView
 * 功能描述：创建报表式列表视图，并启用整行选中、网格线、双击缓冲。
 * 参数说明：parent —— 父窗口；id —— 控件编号；x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkListView(HWND parent, int id, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(WS_EX_CLIENTEDGE, WC_LISTVIEWW, L"",
                                WS_CHILD | WS_VISIBLE | WS_TABSTOP | LVS_REPORT |
                                LVS_SINGLESEL | LVS_SHOWSELALWAYS,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        ListView_SetExtendedListViewStyle(hwnd,
            LVS_EX_FULLROWSELECT | LVS_EX_GRIDLINES);
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
    }
    return hwnd;
}

/* 函数名称：mkGroup
 * 功能描述：创建分组框（带标题的边框，用于表单分区）。
 * 参数说明：parent —— 父窗口；id —— 控件编号；u8 —— 分组标题；
 *            x、y、w、h —— 位置与尺寸
 * 返回值  ：控件句柄 */
static HWND mkGroup(HWND parent, int id, const char *u8, int x, int y, int w, int h)
{
    HWND hwnd = CreateWindowExW(0, L"BUTTON", W(u8),
                                WS_CHILD | WS_VISIBLE | BS_GROUPBOX,
                                x, y, w, h, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
    }
    return hwnd;
}

/* 函数名称：lvColumns
 * 功能描述：为列表视图批量设置列标题与列宽。
 * 参数说明：lv —— 列表视图句柄；titles —— 列标题（UTF-8）数组；
 *            widths —— 列宽数组；n —— 列数
 * 返回值  ：无 */
static void lvColumns(HWND lv, const char **titles, const int *widths, int n)
{
    int i;                                  /* 循环计数器 */
    ListView_DeleteAllItems(lv);
    while (ListView_DeleteColumn(lv, 0)) {
        /* 逐列删除，直到没有列为止 */
    }
    for (i = 0; i < n; i++) {
        LVCOLUMNW col;                      /* 列结构 */
        memset(&col, 0, sizeof(col));
        col.mask = LVCF_TEXT | LVCF_WIDTH | LVCF_FMT;
        col.pszText = (LPWSTR)W(titles[i]);
        col.cx = widths[i];
        col.fmt = LVCFMT_LEFT;
        ListView_InsertColumn(lv, i, &col);
    }
}

/* 函数名称：lvRow
 * 功能描述：向列表视图末尾追加一行数据。
 * 参数说明：lv —— 列表视图句柄；cols —— 各列文本（UTF-8）数组；n —— 列数
 * 返回值  ：无 */
static void lvRow(HWND lv, const char **cols, int n)
{
    int idx = ListView_GetItemCount(lv);    /* 新行的下标 */
    LVITEMW item;                           /* 行结构 */
    int i;                                  /* 循环计数器 */
    memset(&item, 0, sizeof(item));
    item.mask = LVIF_TEXT;
    item.iItem = idx;
    item.pszText = (LPWSTR)W(cols[0]);
    ListView_InsertItem(lv, &item);
    for (i = 1; i < n; i++) {
        ListView_SetItemText(lv, idx, i, (LPWSTR)W(cols[i]));
    }
}

/* 函数名称：lvClear
 * 功能描述：清空列表视图的全部行（保留列定义）。
 * 参数说明：lv —— 列表视图句柄
 * 返回值  ：无 */
static void lvClear(HWND lv)
{
    if (lv != NULL) {
        ListView_DeleteAllItems(lv);
    }
}

/* 函数名称：lvSel
 * 功能描述：取列表视图当前选中行号。
 * 参数说明：lv —— 列表视图句柄
 * 返回值  ：选中行下标，未选中返回 -1 */
static int lvSel(HWND lv)
{
    return ListView_GetNextItem(lv, -1, LVNI_SELECTED);
}

/* 函数名称：lvCell
 * 功能描述：读取列表视图某个单元格的文本。
 * 参数说明：lv —— 列表视图句柄；row —— 行下标；col —— 列下标；
 *            out —— 输出缓冲区；size —— 缓冲区大小
 * 返回值  ：无 */
static void lvCell(HWND lv, int row, int col, char *out, int size)
{
    WCHAR wbuf[512];                        /* 宽字符临时缓冲 */
    wbuf[0] = L'\0';
    if (size <= 0) {
        return;
    }
    out[0] = '\0';
    ListView_GetItemText(lv, row, col, wbuf, (int)(sizeof(wbuf) / sizeof(wbuf[0])));
    toU8(wbuf, out, size);
}

/* 函数名称：setStatus
 * 功能描述：在窗口底部状态栏显示一条操作提示。
 * 参数说明：u8 —— 提示文本（UTF-8）
 * 返回值  ：无 */
static void setStatus(const char *u8)
{
    if (g_hStatus != NULL) {
        SetWindowTextW(g_hStatus, W(u8));
    }
}

/* 函数名称：setHeaderInfo
 * 功能描述：刷新顶部标题栏右侧的经营摘要（品种、库存、预警、临期、销售）。
 * 参数说明：无
 * 返回值  ：无 */
static void setHeaderInfo(void)
{
    char buf[512];                          /* 摘要文本缓冲 */
    snprintf(buf, sizeof(buf),
             "药品品种 %d 种      库存总量 %d 件      库存预警 %d 种      "
             "临期/过期 %d 种      销售 %d 笔 / %ld 件 / %s 元",
             g_statKinds, g_statStock, g_statWarn, g_statNear,
             g_statTimes, g_statQty, yuan(g_statAmt));
    if (g_hHeader != NULL) {
        SetWindowTextW(g_hHeader, W(buf));
    }
}


/* 函数名称：mkComboEdit
 * 功能描述：创建可编辑下拉框（既能选已有分类，也能直接输入新分类）。
 * 参数说明：parent —— 父窗口；id —— 控件编号；x、y、w —— 位置与宽度
 * 返回值  ：控件句柄 */
static HWND mkComboEdit(HWND parent, int id, int x, int y, int w)
{
    HWND hwnd = CreateWindowExW(0, L"COMBOBOX", L"",
                                WS_CHILD | WS_VISIBLE | WS_TABSTOP | WS_VSCROLL |
                                CBS_DROPDOWN | CBS_AUTOHSCROLL,
                                x, y, w, 320, parent, (HMENU)(INT_PTR)id, g_hInst, NULL);
    if (hwnd != NULL) {
        SendMessageW(hwnd, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
    }
    return hwnd;
}


/*======================= 第二部分：各页面控件创建 ====================*/

/* 表单字段的显示名称（下标与 F_XXX 常量一致） */
static const char *g_fieldName[F_COUNT] = {
    "药品名称", "功能分类", "规格", "单位", "单价(元)",
    "库存量", "库存下限", "生产日期", "有效期(月)", "货位"
};

/**
 * 函数名称：pageTitle
 * 功能描述：在页面顶部创建标题与副标题。
 * 参数说明：p —— 页面窗口；title —— 标题；sub —— 副标题（可为 NULL）
 * 返回值  ：无
 */
static void pageTitle(HWND p, const char *title, const char *sub)
{
    mkLabel(p, 0, title, 14, 6, 700, 28, g_fontTitle, RGB(24, 40, 72));
    if (sub != NULL) {
        mkLabel(p, 0, sub, 14, 36, 960, 18, g_fontSmall, RGB(110, 118, 132));
    }
}

/* 函数名称：buildForm
 * 功能描述：在指定页面上创建 10 个表单字段（标签 + 输入框，分类字段为下拉框）。
 * 参数说明：p —— 页面窗口；baseId —— 控件编号基址；form —— 控件句柄数组；
 *            cat —— 输出参数，返回分类下拉框句柄；top —— 表单首行 y 坐标
 * 返回值  ：无 */
static void buildForm(HWND p, int baseId, HWND *form, HWND *cat, int top)
{
    int i;                                  /* 字段下标 */
    for (i = 0; i < F_COUNT; i++) {
        int col = i % 3;                    /* 列号 */
        int row = i / 3;                    /* 行号 */
        int x = 24 + col * 306;             /* 标签 x 坐标 */
        int y = top + row * 38;             /* 本行 y 坐标 */
        mkLabel(p, 0, g_fieldName[i], x, y + 3, 82, 20, g_fontBase, RGB(52, 62, 80));
        if (i == F_CAT) {
            HWND cb = mkComboEdit(p, baseId + i, x + 88, y - 2, 200);
            *cat = cb;
            form[i] = cb;
        } else {
            form[i] = mkEditBox(p, baseId + i, "", x + 88, y - 1, 200, 26);
        }
    }
}

/* 函数名称：buildPage0
 * 功能描述：创建「系统总览」页：6 张指标卡片（WM_PAINT 绘制）+ 分类经营概览
 *           + 临期/库存预警清单，两张表格均由 fillOverviewPanels 动态填充。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage0(HWND p)
{
    static const char *catTitles[5] = { "功能分类", "品种", "库存", "累计销量", "销售额(元)" };
    static const int   catWidths[5] = { 112, 54, 62, 82, 123 };
    static const char *riskTitles[4] = { "编号", "药品名称", "类型", "提示" };
    static const int   riskWidths[4] = { 44, 140, 66, 197 };

    pageTitle(p, "系统总览",
              "药房销售管理系统 —— 覆盖药品入库、查询、修改、删除、临期提醒、库存预警、模拟销售、销售统计与文件持久化");

    /* 左半区：按功能分类汇总的在库结构，兼看销售额贡献 */
    mkGroup(p, 0, " 分类经营概览（按销售额降序） ", 14, 190, 470, 396);
    hOvCatLv = mkListView(p, ID_LV_OVCAT, 24, 214, 450, 362);
    lvColumns(hOvCatLv, catTitles, catWidths, 5);

    /* 右半区：临期/过期与库存不足，按紧急程度排序 */
    mkGroup(p, 0, " 需要优先处理 ", 494, 190, 484, 396);
    hOvRiskLv = mkListView(p, ID_LV_OVRISK, 504, 214, 464, 362);
    lvColumns(hOvRiskLv, riskTitles, riskWidths, 4);

    hOvHint = mkLabel(p, 0, "", 14, 596, 964, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage1
 * 功能描述：创建「药品档案」页：全部药品列表 + 统计信息 + 重载/保存按钮。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage1(HWND p)
{
    static const char *titles[11] = { "编号", "药品名称", "功能分类", "规格", "单位", "单价(元)",
                                      "库存", "累计销量", "库存下限", "生产日期", "货位" };
    static const int widths[11] = { 50, 160, 92, 120, 46, 80, 56, 80, 72, 96, 76 };

    pageTitle(p, "药品档案",
              "全部药品档案来自 drugs.txt，双击某一行可查看该药品的完整信息（含失效日期与剩余天数）");
    hArchLv = mkListView(p, ID_LV_ARCH, 14, 66, 964, 420);
    lvColumns(hArchLv, titles, widths, 11);
    hArchStat = mkLabel(p, ID_LBL_ARCH, "", 14, 496, 964, 22, g_fontBase, RGB(24, 40, 72));
    mkButton(p, ID_BTN_ARCH_SYNC, "重载数据文件", 14, 526, 130, 32);
    mkButton(p, ID_BTN_ARCH_SAVE, "保存到文件", 156, 526, 130, 32);
    mkButton(p, ID_BTN_ARCH_ALL, "刷新列表", 298, 526, 110, 32);
    mkLabel(p, 0, "说明：编号自动分配；重载会丢弃未保存改动；增删改完成后立即写盘。",
            430, 534, 548, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage2
 * 功能描述：创建「新增药品」页：10 个字段的表单 + 保存/重置按钮 + 填写说明。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage2(HWND p)
{
    pageTitle(p, "新增药品（入库）",
              "录入题目要求的药品名称、功能分类、生产日期、库存量、累计销售量等档案信息，编号由系统自动分配");
    mkGroup(p, 0, " 药品档案信息 ", 14, 60, 964, 192);
    buildForm(p, IDB_ADD_BASE, hAddForm, &hAddCat, 90);
    mkButton(p, IDB_ADD + 40, "保存新增药品", 14, 266, 140, 34);
    mkButton(p, IDB_ADD + 41, "重置表单", 166, 266, 110, 34);
    mkLabel(p, IDB_ADD + 42, "", 292, 274, 686, 20, g_fontSmall, RGB(24, 40, 72));
    mkGroup(p, 0, " 填写说明 ", 14, 312, 964, 176);
    mkLabel(p, 0, "· 药品名称必填，且不能与已有药品重名；功能分类可从下拉列表中选择已有分类，也可直接输入新分类。",
            30, 336, 930, 20, g_fontBase, RGB(52, 62, 80));
    mkLabel(p, 0, "· 单价范围 0.01 ~ 99999.00 元；库存量、库存下限为非负整数；有效期月数为正整数（常见 12 / 18 / 24 / 36 个月）。",
            30, 362, 930, 20, g_fontBase, RGB(52, 62, 80));
    mkLabel(p, 0, "· 生产日期必须是 YYYY-MM-DD 格式的合法日期，系统据此与有效期月数推算失效日期，用于临期提醒。",
            30, 388, 930, 20, g_fontBase, RGB(52, 62, 80));
    mkLabel(p, 0, "· 累计销售量用于演示数据，新入库药品一般填 0；货位号为存放位置，如 A-01-1。",
            30, 414, 930, 20, g_fontBase, RGB(52, 62, 80));
    mkLabel(p, IDB_ADD + 43, "", 30, 446, 930, 20, g_fontBase, RGB(150, 40, 40));
}

/* 函数名称：buildPage3
 * 功能描述：创建「查询库存与销量」页：查询方式下拉框 + 关键字 + 结果表 + 合计。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage3(HWND p)
{
    static const char *titles[11] = { "编号", "药品名称", "功能分类", "规格", "单位", "单价(元)",
                                      "库存", "累计销量", "库存下限", "生产日期", "货位" };
    static const int widths[11] = { 50, 160, 92, 120, 46, 80, 56, 80, 72, 96, 76 };

    pageTitle(p, "查询库存与销量",
              "支持按药品名称模糊查询、按功能分类查询、按编号精确查询以及全部浏览，结果表末尾给出库存与销量合计");
    mkLabel(p, 0, "查询方式", 14, 72, 70, 20, g_fontBase, RGB(52, 62, 80));
    hQueryMode = mkCombo(p, ID_CB_QMODE, 86, 68, 160, 300);
    SendMessageW(hQueryMode, CB_ADDSTRING, 0, (LPARAM)L"按名称模糊查询");
    SendMessageW(hQueryMode, CB_ADDSTRING, 0, (LPARAM)L"按功能分类查询");
    SendMessageW(hQueryMode, CB_ADDSTRING, 0, (LPARAM)L"按编号精确查询");
    SendMessageW(hQueryMode, CB_ADDSTRING, 0, (LPARAM)L"浏览全部药品");
    SendMessageW(hQueryMode, CB_SETCURSEL, 0, 0);
    mkLabel(p, 0, "关键字", 258, 72, 56, 20, g_fontBase, RGB(52, 62, 80));
    hQueryKey = mkEditBox(p, ID_E_QKEY, "", 316, 65, 240, 26);
    mkButton(p, ID_BTN_QGO, "查询", 568, 64, 92, 30);
    mkButton(p, ID_BTN_QRESET, "显示全部", 672, 64, 100, 30);
    hQueryLv = mkListView(p, ID_LV_QRES, 14, 108, 964, 396);
    lvColumns(hQueryLv, titles, widths, 11);
    hQuerySum = mkLabel(p, ID_LBL_QSUM, "", 14, 512, 964, 22, g_fontBold, RGB(24, 40, 72));
    mkLabel(p, 0, "提示：关键字支持中文子串模糊匹配（如输入“感冒”可匹配感冒灵颗粒、小儿感冒颗粒）；分类查询会自动列出系统中已有的分类。",
            14, 542, 964, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage4
 * 功能描述：创建「修改 / 删除」页：按编号定位 + 回填表单 + 保存/删除按钮。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage4(HWND p)
{
    pageTitle(p, "修改 / 删除药品",
              "按编号定位药品后，10 个字段会回填到下方表单，修改后保存即写回文件；删除需要二次确认");
    mkLabel(p, 0, "药品编号", 14, 72, 70, 20, g_fontBase, RGB(52, 62, 80));
    hEditId = mkEditBox(p, ID_E_NEAR + 90, "", 86, 65, 90, 26);
    mkButton(p, IDB_EDIT + 30, "查找", 188, 64, 88, 30);
    hEditInfo = mkLabel(p, IDB_EDIT + 31, "请输入编号后点击「查找」", 292, 72, 686, 20, g_fontBase, RGB(24, 40, 72));
    mkGroup(p, 0, " 可修改字段（修改后点击保存） ", 14, 100, 964, 192);
    buildForm(p, IDB_EDIT_BASE, hEditForm, &hEditCat, 130);
    mkButton(p, IDB_EDIT + 32, "保存修改", 14, 306, 130, 34);
    mkButton(p, IDB_EDIT + 33, "删除该药品", 156, 306, 130, 34);
    mkButton(p, IDB_EDIT + 34, "清空表单", 298, 306, 110, 34);
    mkLabel(p, IDB_EDIT + 35, "", 420, 314, 558, 20, g_fontSmall, RGB(110, 118, 132));
    mkLabel(p, 0, "提示：删除采用「二次确认 + 摘链释放」，历史销售流水不会被删除，因此统计报表仍可追溯该药品的销售记录。",
            14, 356, 964, 20, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage5
 * 功能描述：创建「临期药品提醒」页：阈值调整 + 临期列表 + 统计。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage5(HWND p)
{
    static const char *titles[9] = { "编号", "药品名称", "功能分类", "规格", "生产日期",
                                     "失效日期", "剩余天数", "库存", "状态" };
    static const int widths[9] = { 56, 156, 96, 130, 110, 110, 92, 72, 110 };

    pageTitle(p, "临期药品提醒",
              "根据生产日期与有效期月数推算失效日期，剩余天数小于阈值即视为临期，已过期的药品用红色标注");
    mkLabel(p, 0, "临期阈值", 14, 72, 70, 20, g_fontBase, RGB(52, 62, 80));
    hNearDays = mkEditBox(p, ID_E_NEAR, "180", 86, 65, 70, 26);
    mkLabel(p, 0, "天（剩余天数小于该值的药品会被列出）", 164, 72, 300, 20, g_fontBase, RGB(52, 62, 80));
    mkButton(p, ID_BTN_NEARGO, "应用阈值 / 刷新", 470, 64, 140, 30);
    hNearSum = mkLabel(p, ID_LBL_NEARSUM, "", 626, 72, 352, 20, g_fontBold, RGB(150, 40, 40));
    hNearLv = mkListView(p, ID_LV_NEAR, 14, 108, 964, 420);
    lvColumns(hNearLv, titles, widths, 9);
    mkLabel(p, 0, "说明：阈值修改后立即生效并写入 config.txt，下次启动仍然有效；剩余天数为负数表示已经过期，应优先处理。",
            14, 540, 964, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage6
 * 功能描述：创建「库存预警与补货建议」页。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage6(HWND p)
{
    static const char *titles[9] = { "编号", "药品名称", "功能分类", "当前库存", "库存下限",
                                     "缺口数量", "建议进货量", "单价(元)", "预计进货金额(元)" };
    static const int widths[9] = { 56, 170, 96, 92, 92, 92, 104, 96, 130 };

    pageTitle(p, "库存预警与补货建议",
              "库存低于下限即触发预警，程序按缺口从大到小排序，并给出建议进货量与预计进货金额");
    mkButton(p, ID_BTN_WARNGO, "刷新预警", 14, 64, 120, 30);
    hWarnSum = mkLabel(p, ID_LBL_WARNSUM, "", 150, 72, 828, 20, g_fontBold, RGB(150, 40, 40));
    hWarnLv = mkListView(p, ID_LV_WARN, 14, 108, 964, 450);
    lvColumns(hWarnLv, titles, widths, 9);
    mkLabel(p, 0, "说明：建议进货量 = 库存下限 × 3 − 当前库存，用于一次性补足三个下限的安全库存；预计进货金额 = 建议进货量 × 单价。",
            14, 570, 964, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage7
 * 功能描述：创建「模拟销售（收银）」页：候选药品表 + 数量输入 + 确认销售 + 小票。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage7(HWND p)
{
    static const char *titles[5] = { "编号", "药品名称", "规格", "单价(元)", "库存" };
    static const int widths[5] = { 56, 150, 120, 82, 66 };

    pageTitle(p, "模拟销售（收银）",
              "输入药品名称或关键字 → 从候选表中选择药品 → 输入购买数量 → 确认销售，自动扣减库存、写入流水并打印小票");
    mkLabel(p, 0, "药品关键字", 14, 72, 76, 20, g_fontBase, RGB(52, 62, 80));
    hSellKey = mkEditBox(p, ID_E_SKEY, "", 96, 65, 220, 26);
    mkButton(p, ID_BTN_SFIND, "查找候选", 330, 64, 100, 30);
    mkLabel(p, 0, "（留空则列出全部药品）", 440, 72, 200, 20, g_fontSmall, RGB(110, 118, 132));
    hSellCand = mkListView(p, ID_LV_SCAND, 14, 104, 500, 190);
    lvColumns(hSellCand, titles, widths, 5);

    mkGroup(p, 0, " 结算 ", 530, 100, 448, 194);
    hSellPick = mkLabel(p, ID_LBL_SPICK, "未选择药品", 546, 126, 420, 42, g_fontBold, RGB(24, 40, 72));
    mkLabel(p, 0, "购买数量", 546, 182, 70, 22, g_fontBase, RGB(52, 62, 80));
    hSellQty = mkEditBox(p, ID_E_SQTY, "", 618, 178, 80, 26);
    hSellAmt = mkLabel(p, ID_LBL_SAMT, "应收金额：—", 714, 182, 250, 22, g_fontBold, RGB(150, 40, 40));
    mkButton(p, ID_BTN_SSELL, "确认销售（打印小票）", 546, 232, 200, 40);
    mkLabel(p, ID_LBL_SSTAT, "", 760, 244, 210, 20, g_fontSmall, RGB(24, 40, 72));

    mkLabel(p, 0, "销售小票：", 14, 306, 100, 20, g_fontBold, RGB(52, 62, 80));
    hSellReceipt = mkMultiEdit(p, ID_ME_RECEIPT,
        "（尚未产生销售记录。完成一笔销售后，这里会显示带单号、金额与结余库存的小票。）",
        14, 330, 964, 216);
    hSellStat = mkLabel(p, ID_LBL_SSTAT, "", 14, 556, 964, 20, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：buildPage8
 * 功能描述：创建「销售统计报表」页：维度下拉框 + 报表表格 + 导出按钮。
 * 参数说明：p —— 页面窗口
 * 返回值  ：无 */
static void buildPage8(HWND p)
{
    pageTitle(p, "销售统计报表",
              "四个统计维度：销售总览、按功能分类、按药品排行、按月份趋势（含环比），支持一键导出报表文件");
    mkLabel(p, 0, "统计维度", 14, 72, 70, 20, g_fontBase, RGB(52, 62, 80));
    hRepMode = mkCombo(p, ID_CB_RMODE, 86, 68, 190, 320);
    SendMessageW(hRepMode, CB_ADDSTRING, 0, (LPARAM)L"① 销售总览");
    SendMessageW(hRepMode, CB_ADDSTRING, 0, (LPARAM)L"② 按功能分类统计");
    SendMessageW(hRepMode, CB_ADDSTRING, 0, (LPARAM)L"③ 按药品销量排行");
    SendMessageW(hRepMode, CB_ADDSTRING, 0, (LPARAM)L"④ 按月份趋势（环比）");
    SendMessageW(hRepMode, CB_SETCURSEL, 0, 0);
    mkButton(p, ID_BTN_RGO, "刷新报表", 288, 64, 100, 30);
    mkButton(p, ID_BTN_REXPORT, "导出报表文件", 400, 64, 130, 30);
    hRepSum = mkLabel(p, ID_LBL_RSUM, "", 546, 72, 432, 20, g_fontBold, RGB(24, 40, 72));
    hRepLv = mkListView(p, ID_LV_RRES, 14, 108, 964, 426);
    mkLabel(p, 0, "说明：报表由 sales.txt 的销售流水实时聚合而成，占比以合计金额为基数；导出文件为 销售统计报表.txt，保存在程序所在目录。",
            14, 546, 964, 18, g_fontSmall, RGB(110, 118, 132));
}

/* 函数名称：createPages
 * 功能描述：创建 9 个内容页窗口，并调用各自的构建函数生成控件。
 * 参数说明：parent —— 主窗口
 * 返回值  ：无 */
static void createPages(void)
{
    int i;                                  /* 页面下标 */
    RECT rc = { PAGE_X, PAGE_Y, PAGE_X + PAGE_W, PAGE_Y + PAGE_H }; /* 内容页矩形 */
    for (i = 0; i < PAGE_COUNT; i++) {
        g_hPage[i] = CreateWindowExW(0, GUI_CLASS_PAGE, L"",
                                     WS_CHILD | WS_CLIPCHILDREN,
                                     rc.left, rc.top, rc.right - rc.left, rc.bottom - rc.top,
                                     g_hMain, (HMENU)(INT_PTR)(2000 + i), g_hInst, NULL);
        if (g_hPage[i] != NULL) {
            SetWindowLongPtrW(g_hPage[i], GWLP_USERDATA, (LONG_PTR)i);
        }
    }
    buildPage0(g_hPage[0]);
    buildPage1(g_hPage[1]);
    buildPage2(g_hPage[2]);
    buildPage3(g_hPage[3]);
    buildPage4(g_hPage[4]);
    buildPage5(g_hPage[5]);
    buildPage6(g_hPage[6]);
    buildPage7(g_hPage[7]);
    buildPage8(g_hPage[8]);
    showPage(0);
}

/* 函数名称：showPage
 * 功能描述：显示指定内容页，隐藏其余页面，并同步导航选中项与标题栏摘要。
 * 参数说明：idx —— 页面下标
 * 返回值  ：无 */
static void showPage(int idx)
{
    int i;                                  /* 页面下标 */
    if (idx < 0 || idx >= PAGE_COUNT) {
        return;
    }
    g_curPage = idx;
    for (i = 0; i < PAGE_COUNT; i++) {
        ShowWindow(g_hPage[i], (i == idx) ? SW_SHOW : SW_HIDE);
    }
    SendMessageW(g_hNav, LB_SETCURSEL, (WPARAM)idx, 0);
    if (idx == 0) {
        refreshOverview();
        InvalidateRect(g_hPage[0], NULL, TRUE);
    } else if (idx == 1) {
        fillArch();
    } else if (idx == 2) {
        resetAddForm();
    } else if (idx == 5) {
        fillNear();
    } else if (idx == 6) {
        fillWarn();
    } else if (idx == 7) {
        if (hSellCand != NULL && ListView_GetItemCount(hSellCand) == 0) {
            fillCand("");
        }
    } else if (idx == 8) {
        fillReport();
    }
    setHeaderInfo();
}


/*======================= 第三部分：数据刷新与业务逻辑 ==================*/

/* 本部分内部使用的辅助函数原型 */
static void  setCtlText(HWND h, const char *u8);
static void  getCtlText(HWND h, char *out, int n);
static int   getCtlInt(HWND h, int defVal);
static void  appendDrug(Drug *d);
static int   daysLeftOf(const Drug *d);
static const char *categoryOfNameLocal(const char *name);
static void  calcSalesTotal(int *times, long *qty, double *amount);
static void  fillCand(const char *key);
static void  buildReceipt(char *out, int size, const Drug *d, int qty,
                          double amount, const char *no, const char *timeStr);
static void  msgBox(const char *text, UINT icon);
static int   askYes(const char *text);

/* 函数名称：setCtlText
 * 功能描述：设置控件文本（UTF-8 转宽字符）。
 * 参数说明：h —— 控件句柄；u8 —— 文本
 * 返回值  ：无 */
static void setCtlText(HWND h, const char *u8)
{
    if (h != NULL) {
        SetWindowTextW(h, W(u8));
    }
}

/* 函数名称：getCtlText
 * 功能描述：读取控件文本并转换为 UTF-8，同时去掉首尾空白。
 * 参数说明：h —— 控件句柄；out —— 输出缓冲区；n —— 缓冲区大小
 * 返回值  ：无 */
static void getCtlText(HWND h, char *out, int n)
{
    WCHAR wbuf[1024];                       /* 宽字符缓冲 */
    int len;                                /* 字符长度 */
    char raw[2048];                         /* UTF-8 原始缓冲 */
    if (n <= 0) {
        return;
    }
    out[0] = '\0';
    if (h == NULL) {
        return;
    }
    wbuf[0] = L'\0';
    GetWindowTextW(h, wbuf, (int)(sizeof(wbuf) / sizeof(wbuf[0])));
    toU8(wbuf, raw, sizeof(raw));
    len = (int)strlen(raw);
    while (len > 0 && (raw[len - 1] == ' ' || raw[len - 1] == '\r' || raw[len - 1] == '\n' ||
                       raw[len - 1] == '\t')) {
        len--;
    }
    raw[len] = '\0';
    {
        int start = 0;                      /* 首个非空字符下标 */
        while (raw[start] == ' ' || raw[start] == '\t') {
            start++;
        }
        copyStr(out, n, raw + start);
    }
}

/* 函数名称：getCtlInt
 * 功能描述：读取输入框中的整数，非法时返回默认值。
 * 参数说明：h —— 控件句柄；defVal —— 解析失败时的默认值
 * 返回值  ：解析结果 */
static int getCtlInt(HWND h, int defVal)
{
    char buf[64];                           /* 文本缓冲 */
    char *end = NULL;                       /* 解析结束位置 */
    long v;                                 /* 解析结果 */
    getCtlText(h, buf, sizeof(buf));
    if (buf[0] == '\0') {
        return defVal;
    }
    v = strtol(buf, &end, 10);
    if (end == NULL || *end != '\0') {
        return defVal;
    }
    return (int)v;
}

/* 函数名称：msgBox
 * 功能描述：弹出提示对话框。
 * 参数说明：text —— 提示文本（UTF-8）；icon —— 图标类型
 * 返回值  ：无 */
static void msgBox(const char *text, UINT icon)
{
    if (g_testMode) {                       /* 联调模式：把弹窗文本记入日志，不阻塞 */
        FILE *fp = fopen("gui_msg.log", "a");
        if (fp != NULL) {
            fprintf(fp, "[msgbox] %s\n", text);
            fclose(fp);
        }
        return;
    }
    MessageBoxW(g_hMain, W(text), L"药房销售管理系统", MB_OK | icon);
}

/* 函数名称：askYes
 * 功能描述：弹出是否确认对话框。
 * 参数说明：text —— 询问文本
 * 返回值  ：1 表示用户选择「是」，0 表示取消 */
static int askYes(const char *text)
{
    if (g_testMode) {                       /* 联调模式：一律按「是」处理 */
        FILE *fp = fopen("gui_msg.log", "a");
        if (fp != NULL) {
            fprintf(fp, "[askyes] %s\n", text);
            fclose(fp);
        }
        return 1;
    }
    return MessageBoxW(g_hMain, W(text), L"请确认", MB_YESNO | MB_ICONQUESTION) == IDYES;
}

/* 函数名称：appendDrug
 * 功能描述：把新结点追加到药品链表尾部。
 * 参数说明：d —— 药品结点
 * 返回值  ：无 */
static void appendDrug(Drug *d)
{
    if (g_drugHead == NULL) {
        g_drugHead = d;
        return;
    }
    {
        Drug *p = g_drugHead;               /* 遍历指针 */
        while (p->next != NULL) {
            p = p->next;
        }
        p->next = d;
    }
}

/* 函数名称：daysLeftOf
 * 功能描述：计算药品距失效日期的剩余天数（负数表示已过期）。
 * 参数说明：d —— 药品结点
 * 返回值  ：剩余天数 */
static int daysLeftOf(const Drug *d)
{
    char exp[MAX_DATE];                     /* 失效日期 */
    expiryOf(d, exp, sizeof(exp));
    return daysUntil(exp);
}

/* 函数名称：categoryOfNameLocal
 * 功能描述：按药品名称查功能分类（先查在库档案，再查历史流水，最后回退为“—”）。
 * 参数说明：name —— 药品名称
 * 返回值  ：分类字符串 */
static const char *categoryOfNameLocal(const char *name)
{
    Drug *p = g_drugHead;                   /* 药品遍历指针 */
    SaleRecord *r = g_saleHead;             /* 流水遍历指针 */
    for (; p != NULL; p = p->next) {
        if (strcmp(p->name, name) == 0) {
            return p->category;
        }
    }
    for (; r != NULL; r = r->next) {
        if (strcmp(r->drugName, name) == 0) {
            return r->category;
        }
    }
    return "—";
}

/* 函数名称：calcSalesTotal
 * 功能描述：统计销售流水的总笔数、总数量与总金额。
 * 参数说明：times —— 输出笔数；qty —— 输出数量；amount —— 输出金额
 * 返回值  ：无 */
static void calcSalesTotal(int *times, long *qty, double *amount)
{
    SaleRecord *r = g_saleHead;             /* 流水遍历指针 */
    int t = 0;                              /* 笔数 */
    long q = 0;                             /* 数量 */
    double a = 0.0;                         /* 金额 */
    for (; r != NULL; r = r->next) {
        t++;
        q += r->qty;
        a += r->amount;
    }
    if (times != NULL) {
        *times = t;
    }
    if (qty != NULL) {
        *qty = q;
    }
    if (amount != NULL) {
        *amount = a;
    }
}

/* 函数名称：refreshOverview
 * 功能描述：重新统计总览页与标题栏使用的全部经营指标。
 * 参数说明：无
 * 返回值  ：无 */
static void refreshOverview(void)
{
    Drug *p = g_drugHead;                   /* 药品遍历指针 */
    int kinds = countDrugs();               /* 品种数 */
    int stock = totalStock();               /* 库存总量 */
    int warn = 0;                           /* 预警品种数 */
    int nearCnt = 0;                        /* 临期品种数 */
    for (; p != NULL; p = p->next) {
        if (p->stock < p->lowLimit) {
            warn++;
        }
        if (daysLeftOf(p) < g_nearDays) {
            nearCnt++;
        }
    }
    g_statKinds = kinds;
    g_statStock = stock;
    g_statWarn = warn;
    g_statNear = nearCnt;
    calcSalesTotal(&g_statTimes, &g_statQty, &g_statAmt);
}

static int cmpNearLocal(const void *a, const void *b);   /* 临期排序比较器（定义见下文） */

/* 函数名称：fillOverviewPanels
 * 功能描述：填充总览页的两张动态表：左侧按功能分类汇总品种/库存/销量/销售额，
 *           右侧按紧急程度列出临期、过期与库存不足的药品。
 * 参数说明：无
 * 返回值  ：无 */
static void fillOverviewPanels(void)
{
    typedef struct CatRow {
        char   name[MAX_CAT];               /* 功能分类名称 */
        int    kinds;                       /* 该分类品种数 */
        int    stock;                       /* 该分类库存合计 */
        int    sold;                        /* 该分类累计销量合计 */
        double amt;                         /* 该分类销售金额合计 */
    } CatRow;
    CatRow cats[64];                        /* 分类聚合表（演示数据 10 类，留足余量） */
    int nCat = 0;                           /* 已聚合的分类数 */
    int i, j;                               /* 循环下标 */
    Drug *p;                                /* 药品遍历指针 */
    SaleRecord *r;                          /* 流水遍历指针 */
    char buf[256];                          /* 底部提示文本 */

    if (hOvCatLv == NULL || hOvRiskLv == NULL) {
        return;
    }

    /* 1. 在药品链表中收集分类，并累加品种数、库存与累计销量 */
    for (p = g_drugHead; p != NULL; p = p->next) {
        for (i = 0; i < nCat; i++) {
            if (strcmp(cats[i].name, p->category) == 0) {
                break;
            }
        }
        if (i == nCat) {
            if (nCat >= (int)(sizeof(cats) / sizeof(cats[0]))) {
                continue;
            }
            snprintf(cats[nCat].name, sizeof(cats[nCat].name), "%s", p->category);
            cats[nCat].kinds = 0;
            cats[nCat].stock = 0;
            cats[nCat].sold = 0;
            cats[nCat].amt = 0.0;
            nCat++;
        }
        cats[i].kinds++;
        cats[i].stock += p->stock;
        cats[i].sold += p->sold;
    }

    /* 2. 销售金额按流水记录的分类累加（已下架药品仍有历史流水） */
    for (r = g_saleHead; r != NULL; r = r->next) {
        for (i = 0; i < nCat; i++) {
            if (strcmp(cats[i].name, r->category) == 0) {
                cats[i].amt += r->amount;
                break;
            }
        }
    }

    /* 3. 按销售额降序做插入排序（分类数很少，插入排序足够） */
    for (i = 1; i < nCat; i++) {
        CatRow cur = cats[i];               /* 待插入的分类 */
        j = i - 1;
        while (j >= 0 && cats[j].amt < cur.amt) {
            cats[j + 1] = cats[j];
            j--;
        }
        cats[j + 1] = cur;
    }

    lvClear(hOvCatLv);
    for (i = 0; i < nCat; i++) {
        const char *cols[5];                /* 一行各列文本 */
        cols[0] = cats[i].name;
        cols[1] = intStr(cats[i].kinds);
        cols[2] = intStr(cats[i].stock);
        cols[3] = intStr(cats[i].sold);
        cols[4] = yuan(cats[i].amt);
        lvRow(hOvCatLv, cols, 5);
    }

    /* 4. 右侧清单：先按剩余天数升序放临期/过期，再补库存低于下限的品种 */
    {
        ExpiryPair *arr = NULL;             /* 临期药品动态数组 */
        int n = 0, cap = 0;                 /* 元素个数与容量 */
        int shown = 0;                      /* 已输出行数 */
        for (p = g_drugHead; p != NULL; p = p->next) {
            int left = daysLeftOf(p);       /* 剩余天数 */
            if (left < g_nearDays) {
                if (n >= cap) {
                    int newCap = (cap == 0) ? 16 : cap * 2;
                    ExpiryPair *tmp = (ExpiryPair *)realloc(arr, (size_t)newCap * sizeof(ExpiryPair));
                    if (tmp == NULL) {
                        break;
                    }
                    arr = tmp;
                    cap = newCap;
                }
                arr[n].drug = p;
                arr[n].daysLeft = left;
                n++;
            }
        }
        if (n > 1) {
            qsort(arr, (size_t)n, sizeof(ExpiryPair), cmpNearLocal);
        }
        lvClear(hOvRiskLv);
        for (i = 0; i < n && shown < 12; i++) {
            const char *cols[4];            /* 一行各列文本 */
            char tip[48];                   /* 剩余天数提示 */
            if (arr[i].daysLeft < 0) {
                snprintf(tip, sizeof(tip), "已过期 %d 天", -arr[i].daysLeft);
            } else {
                snprintf(tip, sizeof(tip), "剩余 %d 天", arr[i].daysLeft);
            }
            cols[0] = intStr(arr[i].drug->id);
            cols[1] = arr[i].drug->name;
            cols[2] = (arr[i].daysLeft < 0) ? "已过期" : "临期";
            cols[3] = tip;
            lvRow(hOvRiskLv, cols, 4);
            shown++;
        }
        for (p = g_drugHead; p != NULL && shown < 12; p = p->next) {
            if (p->stock < p->lowLimit && daysLeftOf(p) >= g_nearDays) {
                const char *cols[4];        /* 一行各列文本 */
                char tip[64];               /* 缺口与进货建议 */
                snprintf(tip, sizeof(tip), "缺口 %d，建议进 %d",
                         p->lowLimit - p->stock, p->lowLimit * 3 - p->stock);
                cols[0] = intStr(p->id);
                cols[1] = p->name;
                cols[2] = "库存预警";
                cols[3] = tip;
                lvRow(hOvRiskLv, cols, 4);
                shown++;
            }
        }
        if (shown == 0) {
            const char *cols[4] = { "—", "全部正常", "—", "暂无临期或库存预警药品" };
            lvRow(hOvRiskLv, cols, 4);
        }
        free(arr);
        snprintf(buf, sizeof(buf),
                 "共 %d 个功能分类、%d 种药品；需优先处理 %d 项（临期/过期 %d 种、库存预警 %d 种），"
                 "数据随每次增删改售操作即时刷新。",
                 nCat, g_statKinds, g_statNear + g_statWarn, g_statNear, g_statWarn);
        setCtlText(hOvHint, buf);
    }
}

/* 函数名称：refreshAll
 * 功能描述：全局刷新：统计指标 + 标题栏 + 各页数据。
 * 参数说明：无
 * 返回值  ：无 */
static void refreshAll(void)
{
    refreshOverview();
    setHeaderInfo();
    fillOverviewPanels();
    fillArch();
    fillQuery();
    fillAddCat();
    fillNear();
    fillWarn();
    fillReport();
    InvalidateRect(g_hPage[0], NULL, TRUE);
}

/*============================ 药品档案页 ==========================*/
/* 函数名称：fillArch
 * 功能描述：把药品链表填充到「药品档案」列表。
 * 参数说明：无
 * 返回值  ：无 */
static void fillArch(void)
{
    static const int widths[11] = { 56, 150, 92, 120, 56, 86, 66, 86, 86, 104, 80 };
    static const char *titles[11] = { "编号", "药品名称", "功能分类", "规格", "单位", "单价(元)",
                                      "库存", "累计销量", "库存下限", "生产日期", "货位" };
    Drug *p = g_drugHead;                   /* 遍历指针 */
    char buf[512];                          /* 统计文本缓冲 */
    if (hArchLv == NULL) {
        return;
    }
    if (ListView_GetColumnWidth(hArchLv, 0) == 0) {
        lvColumns(hArchLv, titles, widths, 11);
    }
    lvClear(hArchLv);
    for (; p != NULL; p = p->next) {
        const char *cols[11];               /* 一行各列文本 */
        cols[0] = intStr(p->id);
        cols[1] = p->name;
        cols[2] = p->category;
        cols[3] = p->spec;
        cols[4] = p->unit;
        cols[5] = yuan(p->price);
        cols[6] = intStr(p->stock);
        cols[7] = intStr(p->sold);
        cols[8] = intStr(p->lowLimit);
        cols[9] = p->produceDate;
        cols[10] = p->shelf;
        lvRow(hArchLv, cols, 11);
    }
    {
        long soldSum = 0;                   /* 累计销量合计 */
        for (p = g_drugHead; p != NULL; p = p->next) {
            soldSum += p->sold;
        }
        snprintf(buf, sizeof(buf), "共 %d 种药品，库存合计 %d 件，累计销量合计 %ld 件；数据目录：%s",
                 g_statKinds, g_statStock, soldSum, g_dataDirShow);
    }
    setCtlText(hArchStat, buf);
}

/*============================= 查询页 =============================*/
/* 函数名称：fillQuery
 * 功能描述：按当前查询方式与关键字刷新查询结果表与合计信息。
 * 参数说明：无
 * 返回值  ：无 */
static void fillQuery(void)
{
    int mode = 0;                           /* 查询方式 */
    char key[MAX_NAME];                     /* 关键字 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int found = 0;                          /* 命中条数 */
    int stockSum = 0;                       /* 命中记录库存合计 */
    int soldSum = 0;                        /* 命中记录销量合计 */
    char buf[256];                          /* 合计文本缓冲 */

    if (hQueryLv == NULL) {
        return;
    }
    if (hQueryMode != NULL) {
        mode = (int)SendMessageW(hQueryMode, CB_GETCURSEL, 0, 0);
    }
    if (mode < 0) {
        mode = 0;
    }
    getCtlText(hQueryKey, key, sizeof(key));
    lvClear(hQueryLv);
    for (; p != NULL; p = p->next) {
        int hit = 0;                        /* 本条是否命中 */
        if (mode == 3) {
            hit = 1;
        } else if (mode == 0) {
            hit = (key[0] == '\0') ? 1 : matchName(p->name, key);
        } else if (mode == 1) {
            hit = (key[0] == '\0') ? 0 : (strcmp(p->category, key) == 0);
        } else {
            int wantId = atoi(key);         /* 用户输入的编号 */
            hit = (wantId == p->id);
        }
        if (hit) {
            const char *cols[11];           /* 一行各列文本 */
            cols[0] = intStr(p->id);
            cols[1] = p->name;
            cols[2] = p->category;
            cols[3] = p->spec;
            cols[4] = p->unit;
            cols[5] = yuan(p->price);
            cols[6] = intStr(p->stock);
            cols[7] = intStr(p->sold);
            cols[8] = intStr(p->lowLimit);
            cols[9] = p->produceDate;
            cols[10] = p->shelf;
            lvRow(hQueryLv, cols, 11);
            found++;
            stockSum += p->stock;
            soldSum += p->sold;
        }
    }
    snprintf(buf, sizeof(buf),
             "查询结果：%d 条记录；库存合计 %d 件；累计销量合计 %d 件。",
             found, stockSum, soldSum);
    setCtlText(hQuerySum, buf);
    setStatus(found > 0 ? "查询完成。" : "没有符合条件的药品，请调整关键字或查询方式。");
}

/*============================= 临期页 =============================*/
/* 比较函数：按剩余天数升序，用于临期报表排序 */
static int cmpNearLocal(const void *a, const void *b)
{
    const ExpiryPair *pa = (const ExpiryPair *)a;
    const ExpiryPair *pb = (const ExpiryPair *)b;
    return pa->daysLeft - pb->daysLeft;
}

/* 函数名称：fillNear
 * 功能描述：按当前阈值筛选临期/过期药品，按剩余天数升序显示。
 * 参数说明：无
 * 返回值  ：无 */
static void fillNear(void)
{
    ExpiryPair *arr = NULL;                 /* 动态数组 */
    int n = 0, cap = 0;                     /* 元素个数与容量 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    char buf[256];                          /* 统计文本 */
    int i;                                  /* 循环计数器 */

    if (hNearLv == NULL) {
        return;
    }
    for (; p != NULL; p = p->next) {
        int left = daysLeftOf(p);           /* 剩余天数 */
        if (left < g_nearDays) {
            if (n >= cap) {
                int newCap = (cap == 0) ? 32 : cap * 2;
                ExpiryPair *tmp = (ExpiryPair *)realloc(arr, (size_t)newCap * sizeof(ExpiryPair));
                if (tmp == NULL) {
                    break;
                }
                arr = tmp;
                cap = newCap;
            }
            arr[n].drug = p;
            arr[n].daysLeft = left;
            n++;
        }
    }
    if (n > 1) {
        qsort(arr, (size_t)n, sizeof(ExpiryPair), cmpNearLocal);
    }
    lvClear(hNearLv);
    for (i = 0; i < n; i++) {
        Drug *d = arr[i].drug;              /* 当前药品 */
        char exp[MAX_DATE];                 /* 失效日期 */
        const char *cols[9];                /* 一行各列文本 */
        char leftBuf[32];                   /* 剩余天数文本 */
        char stkBuf[32];                    /* 库存文本 */
        expiryOf(d, exp, sizeof(exp));
        snprintf(leftBuf, sizeof(leftBuf), "%d 天", arr[i].daysLeft);
        snprintf(stkBuf, sizeof(stkBuf), "%d %s", d->stock, d->unit);
        cols[0] = intStr(d->id);
        cols[1] = d->name;
        cols[2] = d->category;
        cols[3] = d->spec;
        cols[4] = d->produceDate;
        cols[5] = exp;
        cols[6] = leftBuf;
        cols[7] = stkBuf;
        cols[8] = (arr[i].daysLeft < 0) ? "已过期" : "临期待处理";
        lvRow(hNearLv, cols, 9);
    }
    {
        int expired = 0;                    /* 已过期品种数 */
        for (i = 0; i < n; i++) {
            if (arr[i].daysLeft < 0) {
                expired++;
            }
        }
        snprintf(buf, sizeof(buf), "阈值 %d 天：共 %d 种药品需要关注（其中已过期 %d 种）。",
                 g_nearDays, n, expired);
    }
    setCtlText(hNearSum, buf);
    setCtlText(hNearDays, intStr(g_nearDays));
    free(arr);
}

/*============================= 预警页 =============================*/
/* 函数名称：fillWarn
 * 功能描述：列出库存低于下限的药品，按缺口从大到小排序并给出补货建议。
 * 参数说明：无
 * 返回值  ：无 */
static void fillWarn(void)
{
    Drug **list = NULL;                     /* 指针数组 */
    int n = 0, cap = 0;                     /* 元素个数与容量 */
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int i, j;                               /* 循环计数器 */
    double totalMoney = 0.0;                /* 预计进货总金额 */
    char buf[256];                          /* 统计文本 */

    if (hWarnLv == NULL) {
        return;
    }
    for (; p != NULL; p = p->next) {
        if (p->stock < p->lowLimit) {
            if (n >= cap) {
                int newCap = (cap == 0) ? 32 : cap * 2;
                Drug **tmp = (Drug **)realloc(list, (size_t)newCap * sizeof(Drug *));
                if (tmp == NULL) {
                    break;
                }
                list = tmp;
                cap = newCap;
            }
            list[n++] = p;
        }
    }
    /* 按缺口（下限 − 库存）从大到小做插入排序 */
    for (i = 1; i < n; i++) {
        Drug *cur = list[i];                /* 待插入元素 */
        int gapCur = cur->lowLimit - cur->stock;
        j = i - 1;
        while (j >= 0 && (list[j]->lowLimit - list[j]->stock) < gapCur) {
            list[j + 1] = list[j];
            j--;
        }
        list[j + 1] = cur;
    }
    lvClear(hWarnLv);
    for (i = 0; i < n; i++) {
        Drug *d = list[i];                  /* 当前药品 */
        int gap = d->lowLimit - d->stock;   /* 缺口数量 */
        int suggest = d->lowLimit * 3 - d->stock; /* 建议进货量 */
        double money = suggest * d->price;  /* 预计进货金额 */
        const char *cols[9];                /* 一行各列文本 */
        totalMoney += money;
        cols[0] = intStr(d->id);
        cols[1] = d->name;
        cols[2] = d->category;
        cols[3] = intStr(d->stock);
        cols[4] = intStr(d->lowLimit);
        cols[5] = intStr(gap);
        cols[6] = intStr(suggest);
        cols[7] = yuan(d->price);
        cols[8] = yuan(money);
        lvRow(hWarnLv, cols, 9);
    }
    if (n == 0) {
        snprintf(buf, sizeof(buf), "全部药品库存均高于下限，无需补货。");
    } else {
        snprintf(buf, sizeof(buf), "共 %d 种药品低于库存下限，预计补货金额 %s 元。",
                 n, yuan(totalMoney));
    }
    setCtlText(hWarnSum, buf);
    free(list);
}

/*============================= 统计页 =============================*/
/* 函数名称：fillReport
 * 功能描述：按当前统计维度生成报表数据并填充到报表表格。
 * 参数说明：无
 * 返回值  ：无 */
static void fillReport(void)
{
    int mode = 0;                           /* 统计维度 */
    SumItem *arr = NULL;                    /* 聚合数组 */
    int n = 0;                              /* 元素个数 */
    int i;                                  /* 循环计数器 */
    int times = 0;                          /* 销售笔数 */
    long qty = 0;                           /* 销售数量 */
    double amt = 0.0;                       /* 销售金额 */
    char buf[512];                          /* 汇总文本 */

    if (hRepLv == NULL) {
        return;
    }
    if (hRepMode != NULL) {
        mode = (int)SendMessageW(hRepMode, CB_GETCURSEL, 0, 0);
    }
    if (mode < 0) {
        mode = 0;
    }
    calcSalesTotal(&times, &qty, &amt);

    if (mode == 0) {
        static const char *titles[2] = { "统计指标", "数值" };
        static const int widths[2] = { 320, 620 };
        lvColumns(hRepLv, titles, widths, 2);
        {
            int kinds = 0;                  /* 动销品种数 */
            const char *bestName = "—";     /* 最畅销药品 */
            int bestQty = -1;               /* 最畅销销量 */
            SumItem *drugs = NULL;          /* 药品维度聚合 */
            int dn;                         /* 药品维度元素个数 */
            char line[256];                 /* 临时文本 */
            const char *rows[14][2];        /* 报表行 */
            int rc = 0;                     /* 行号 */
            char bufTimes[32], bufQty[32], bufAmt[32], bufAvg[32], bufPer[32];

            dn = aggSales(2, &drugs);
            kinds = dn;
            for (i = 0; i < dn; i++) {
                if (drugs[i].qty > bestQty) {
                    bestQty = drugs[i].qty;
                    bestName = drugs[i].key;
                }
            }
            snprintf(bufTimes, sizeof(bufTimes), "%d 笔", times);
            snprintf(bufQty, sizeof(bufQty), "%ld 件", qty);
            snprintf(bufAmt, sizeof(bufAmt), "%s 元", yuan(amt));
            snprintf(bufAvg, sizeof(bufAvg), "%s 元",
                     yuan(times > 0 ? amt / times : 0.0));
            snprintf(bufPer, sizeof(bufPer), "%.2f 件",
                     times > 0 ? (double)qty / times : 0.0);
            rows[rc][0] = "销售笔数";      rows[rc][1] = bufTimes; rc++;
            rows[rc][0] = "合计销售数量";  rows[rc][1] = bufQty; rc++;
            rows[rc][0] = "合计销售金额";  rows[rc][1] = bufAmt; rc++;
            rows[rc][0] = "客单价（每笔金额）"; rows[rc][1] = bufAvg; rc++;
            rows[rc][0] = "每笔平均件数";  rows[rc][1] = bufPer; rc++;
            rows[rc][0] = "动销品种数";    rows[rc][1] = intStr(kinds); rc++;
            snprintf(line, sizeof(line), "%s（%d 件）", bestName, bestQty);
            rows[rc][0] = "最畅销药品";    rows[rc][1] = line; rc++;
            rows[rc][0] = "当前在库品种";  rows[rc][1] = intStr(g_statKinds); rc++;
            rows[rc][0] = "当前库存总量";  rows[rc][1] = intStr(g_statStock); rc++;
            rows[rc][0] = "库存预警品种";  rows[rc][1] = intStr(g_statWarn); rc++;
            rows[rc][0] = "临期/过期品种"; rows[rc][1] = intStr(g_statNear); rc++;
            rows[rc][0] = "数据来源";      rows[rc][1] = "sales.txt（销售流水）、drugs.txt（药品档案）"; rc++;
            for (i = 0; i < rc; i++) {
                lvRow(hRepLv, rows[i], 2);
            }
            free(drugs);
        }
        snprintf(buf, sizeof(buf), "销售总览：%d 笔 / %ld 件 / %s 元", times, qty, yuan(amt));
        setCtlText(hRepSum, buf);
        return;
    }

    n = aggSales(mode, &arr);
    if (mode == 1) {
        static const char *titles[5] = { "功能分类", "销量(件)", "销售额(元)", "销售笔数", "金额占比" };
        static const int widths[5] = { 220, 150, 200, 160, 180 };
        lvColumns(hRepLv, titles, widths, 5);
        qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByAmountDesc);
        for (i = 0; i < n; i++) {
            char share[32];                 /* 占比文本 */
            const char *cols[5];
            snprintf(share, sizeof(share), "%.1f%%",
                     amt > 0 ? arr[i].amount * 100.0 / amt : 0.0);
            cols[0] = arr[i].key;
            cols[1] = intStr(arr[i].qty);
            cols[2] = yuan(arr[i].amount);
            cols[3] = intStr(arr[i].times);
            cols[4] = share;
            lvRow(hRepLv, cols, 5);
        }
        snprintf(buf, sizeof(buf), "按功能分类：%d 个分类，合计 %s 元", n, yuan(amt));
    } else if (mode == 2) {
        static const char *titles[7] = { "排名", "药品名称", "功能分类", "销量(件)", "销售额(元)", "销售笔数", "金额占比" };
        static const int widths[7] = { 60, 210, 130, 110, 150, 110, 140 };
        lvColumns(hRepLv, titles, widths, 7);
        qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByQtyDesc);
        for (i = 0; i < n && i < 15; i++) {
            char share[32];                 /* 占比文本 */
            const char *cols[7];
            snprintf(share, sizeof(share), "%.1f%%",
                     amt > 0 ? arr[i].amount * 100.0 / amt : 0.0);
            cols[0] = intStr(i + 1);
            cols[1] = arr[i].key;
            cols[2] = categoryOfNameLocal(arr[i].key);
            cols[3] = intStr(arr[i].qty);
            cols[4] = yuan(arr[i].amount);
            cols[5] = intStr(arr[i].times);
            cols[6] = share;
            lvRow(hRepLv, cols, 7);
        }
        {
            double top3 = 0.0;              /* 前三名金额 */
            int k;                          /* 循环计数器 */
            for (k = 0; k < n && k < 3; k++) {
                top3 += arr[k].amount;
            }
            snprintf(buf, sizeof(buf), "销量排行：共 %d 种药品动销，前三名合计占 %s",
                     n, yuan(top3));
        }
    } else {
        static const char *titles[5] = { "月份", "销量(件)", "销售额(元)", "销售笔数", "环比增长" };
        static const int widths[5] = { 200, 150, 200, 160, 200 };
        lvColumns(hRepLv, titles, widths, 5);
        qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByKeyAsc);
        for (i = 0; i < n; i++) {
            char mom[32];                   /* 环比文本 */
            const char *cols[5];
            if (i == 0) {
                snprintf(mom, sizeof(mom), "—");
            } else if (arr[i - 1].amount > 0.0) {
                double rate = (arr[i].amount - arr[i - 1].amount) * 100.0 / arr[i - 1].amount;
                snprintf(mom, sizeof(mom), "%+.1f%%", rate);
            } else {
                snprintf(mom, sizeof(mom), "—");
            }
            cols[0] = arr[i].key;
            cols[1] = intStr(arr[i].qty);
            cols[2] = yuan(arr[i].amount);
            cols[3] = intStr(arr[i].times);
            cols[4] = mom;
            lvRow(hRepLv, cols, 5);
        }
        snprintf(buf, sizeof(buf), "月度趋势：%d 个月，合计 %s 元", n, yuan(amt));
    }
    setCtlText(hRepSum, buf);
    free(arr);
}


/*======================= 第四部分：表单、销售与导出 ==================*/

/* 函数名称：fillAddCat
 * 功能描述：把系统中已有的功能分类去重后填入新增页的分类下拉框。
 * 参数说明：无
 * 返回值  ：无 */
static void fillAddCat(void)
{
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int shown = 0;                          /* 已加入的分类数 */
    if (hAddCat == NULL) {
        return;
    }
    SendMessageW(hAddCat, CB_RESETCONTENT, 0, 0);
    for (; p != NULL && shown < 40; p = p->next) {
        int dup = 0;                        /* 是否重复 */
        int cnt = (int)SendMessageW(hAddCat, CB_GETCOUNT, 0, 0);
        int i;                              /* 循环计数器 */
        WCHAR exist[128];                   /* 已存在的项文本 */
        for (i = 0; i < cnt; i++) {
            exist[0] = L'\0';
            SendMessageW(hAddCat, CB_GETLBTEXT, (WPARAM)i, (LPARAM)exist);
            if (wcscmp(exist, W(p->category)) == 0) {
                dup = 1;
                break;
            }
        }
        if (!dup) {
            SendMessageW(hAddCat, CB_ADDSTRING, 0, (LPARAM)W(p->category));
            shown++;
        }
    }
}

/* 函数名称：resetAddForm
 * 功能描述：清空新增页表单，并填入常用默认值（今天日期、24 个月有效期、下限 10）。
 * 参数说明：无
 * 返回值  ：无 */
static void resetAddForm(void)
{
    char today[MAX_DATE];                   /* 今天的日期 */
    int i;                                  /* 循环计数器 */
    todayString(today, sizeof(today));
    for (i = 0; i < F_COUNT; i++) {
        setCtlText(hAddForm[i], "");
    }
    setCtlText(hAddCat, "");
    setCtlText(hAddForm[F_UNIT], "盒");
    setCtlText(hAddForm[F_STOCK], "0");
    setCtlText(hAddForm[F_LOW], "10");
    setCtlText(hAddForm[F_DATE], today);
    setCtlText(hAddForm[F_MONTH], "24");
    setCtlText(g_hPage[2] != NULL ? GetDlgItem(g_hPage[2], IDB_ADD + 42) : NULL, "");
}

/* 函数名称：resetEditForm
 * 功能描述：清空修改页表单与当前定位的药品。
 * 参数说明：无
 * 返回值  ：无 */
static void resetEditForm(void)
{
    int i;                                  /* 循环计数器 */
    g_editSel = NULL;
    for (i = 0; i < F_COUNT; i++) {
        setCtlText(hEditForm[i], "");
    }
    setCtlText(hEditCat, "");
    setCtlText(hEditInfo, "请输入编号后点击「查找」");
    setCtlText(GetDlgItem(g_hPage[4], IDB_EDIT + 35), "");
}

/* 函数名称：fillForm
 * 功能描述：把药品数据回填到表单。
 * 参数说明：form —— 表单控件数组；cat —— 分类下拉框；d —— 药品结点
 * 返回值  ：无 */
static void fillForm(HWND *form, HWND cat, const Drug *d)
{
    char buf[64];                           /* 数字转文本缓冲 */
    setCtlText(form[F_NAME], d->name);
    setCtlText(cat, d->category);
    setCtlText(form[F_SPEC], d->spec);
    setCtlText(form[F_UNIT], d->unit);
    snprintf(buf, sizeof(buf), "%.2f", d->price);
    setCtlText(form[F_PRICE], buf);
    snprintf(buf, sizeof(buf), "%d", d->stock);
    setCtlText(form[F_STOCK], buf);
    snprintf(buf, sizeof(buf), "%d", d->lowLimit);
    setCtlText(form[F_LOW], buf);
    setCtlText(form[F_DATE], d->produceDate);
    snprintf(buf, sizeof(buf), "%d", d->validMonths);
    setCtlText(form[F_MONTH], buf);
    setCtlText(form[F_SHELF], d->shelf);
}

/* 函数名称：showEditDrug
 * 功能描述：在修改页显示指定药品的档案，并给出失效日期与剩余天数提示。
 * 参数说明：d —— 药品结点
 * 返回值  ：无 */
static void showEditDrug(Drug *d)
{
    char info[512];                         /* 提示文本 */
    char exp[MAX_DATE];                     /* 失效日期 */
    int left;                               /* 剩余天数 */
    if (d == NULL) {
        return;
    }
    g_editSel = d;
    fillForm(hEditForm, hEditCat, d);
    expiryOf(d, exp, sizeof(exp));
    left = daysUntil(exp);
    snprintf(info, sizeof(info),
             "已定位：编号 %d ｜ %s ｜ 当前库存 %d %s ｜ 单价 %s 元 ｜ 失效日期 %s（%s %d 天）",
             d->id, d->name, d->stock, d->unit, yuan(d->price), exp,
             left < 0 ? "已过期" : "剩余", left < 0 ? -left : left);
    setCtlText(hEditInfo, info);
    setCtlText(GetDlgItem(g_hPage[4], IDB_EDIT + 35), "修改完成后点击「保存修改」立即写回 drugs.txt。");
}

/* 函数名称：collectForm
 * 功能描述：读取表单内容并做合法性校验，通过后填充到 Drug 结构。
 * 参数说明：form —— 表单控件数组；cat —— 分类下拉框；out —— 输出结构；
 *            err —— 出错信息缓冲区（建议 256 字节）
 * 返回值  ：1 表示校验通过，0 表示存在错误（err 中给出原因） */
static int collectForm(HWND *form, HWND cat, Drug *out, char *err)
{
    char name[MAX_NAME], category[MAX_CAT], spec[MAX_SPEC], unit[MAX_UNIT];
    char date[MAX_DATE], shelf[MAX_SHELF];
    char buf[128];                          /* 数字文本缓冲 */
    char *end = NULL;                       /* 解析结束位置 */
    double price;                           /* 单价 */
    long stock, low, months;                /* 库存、下限、有效期月数 */
    int y, m, dd;                           /* 日期的年月日 */

    memset(out, 0, sizeof(Drug));
    getCtlText(form[F_NAME], name, sizeof(name));
    getCtlText(cat, category, sizeof(category));
    getCtlText(form[F_SPEC], spec, sizeof(spec));
    getCtlText(form[F_UNIT], unit, sizeof(unit));
    getCtlText(form[F_DATE], date, sizeof(date));
    getCtlText(form[F_SHELF], shelf, sizeof(shelf));

    if (name[0] == '\0') {
        snprintf(err, 256, "药品名称不能为空。");
        return 0;
    }
    if (category[0] == '\0') {
        snprintf(err, 256, "功能分类不能为空，可从下拉列表中选择或直接输入新的分类。");
        return 0;
    }

    getCtlText(form[F_PRICE], buf, sizeof(buf));
    price = strtod(buf, &end);
    if (buf[0] == '\0' || end == NULL || *end != '\0' || price < 0.01 || price > 99999.0) {
        snprintf(err, 256, "单价格式不正确，请输入 0.01 ~ 99999.00 之间的数字（如 12.50）。");
        return 0;
    }
    getCtlText(form[F_STOCK], buf, sizeof(buf));
    stock = strtol(buf, &end, 10);
    if (buf[0] == '\0' || end == NULL || *end != '\0' || stock < 0 || stock > 1000000) {
        snprintf(err, 256, "库存量必须是 0 ~ 1000000 之间的整数。");
        return 0;
    }
    getCtlText(form[F_LOW], buf, sizeof(buf));
    low = strtol(buf, &end, 10);
    if (buf[0] == '\0' || end == NULL || *end != '\0' || low < 0 || low > 1000000) {
        snprintf(err, 256, "库存下限必须是 0 ~ 1000000 之间的整数。");
        return 0;
    }
    if (parseDate(date, &y, &m, &dd) != 1) {
        snprintf(err, 256, "生产日期格式不正确，应为 YYYY-MM-DD 的合法日期（如 2025-01-15）。");
        return 0;
    }
    getCtlText(form[F_MONTH], buf, sizeof(buf));
    months = strtol(buf, &end, 10);
    if (buf[0] == '\0' || end == NULL || *end != '\0' || months < 1 || months > 120) {
        snprintf(err, 256, "有效期月数必须是 1 ~ 120 之间的整数（常见 12、18、24、36）。");
        return 0;
    }
    if (unit[0] == '\0') {
        snprintf(unit, sizeof(unit), "盒");
    }
    if (spec[0] == '\0') {
        snprintf(spec, sizeof(spec), "—");
    }
    if (shelf[0] == '\0') {
        snprintf(shelf, sizeof(shelf), "—");
    }

    copyStr(out->name, sizeof(out->name), name);
    copyStr(out->category, sizeof(out->category), category);
    copyStr(out->spec, sizeof(out->spec), spec);
    copyStr(out->unit, sizeof(out->unit), unit);
    copyStr(out->produceDate, sizeof(out->produceDate), date);
    copyStr(out->shelf, sizeof(out->shelf), shelf);
    out->price = price;
    out->stock = (int)stock;
    out->lowLimit = (int)low;
    out->validMonths = (int)months;
    return 1;
}

/* 函数名称：saveAllAndRefresh
 * 功能描述：把药品、流水与参数写回三个数据文件，并刷新整个界面。
 * 参数说明：无
 * 返回值  ：无 */
static void saveAllAndRefresh(void)
{
    int ok = 1;                             /* 保存是否全部成功 */
    ok = saveDrugs() && ok;
    ok = saveSales() && ok;
    saveConfig();
    refreshAll();
    setStatus(ok ? "数据已保存到 drugs.txt / sales.txt / config.txt。"
                 : "保存数据文件时出现异常，请检查目录写权限。");
}

/*=========================== 模拟销售页 ===========================*/
/* 函数名称：fillCand
 * 功能描述：按关键字把候选药品填入销售页候选表。
 * 参数说明：key —— 名称关键字（空字符串表示全部）
 * 返回值  ：无 */
static void fillCand(const char *key)
{
    Drug *p = g_drugHead;                   /* 遍历指针 */
    int n = 0;                              /* 候选数量 */
    g_sellSel = NULL;
    if (hSellCand == NULL) {
        return;
    }
    lvClear(hSellCand);
    for (; p != NULL; p = p->next) {
        if (key == NULL || key[0] == '\0' || matchName(p->name, key)) {
            const char *cols[5];
            cols[0] = intStr(p->id);
            cols[1] = p->name;
            cols[2] = p->spec;
            cols[3] = yuan(p->price);
            cols[4] = intStr(p->stock);
            lvRow(hSellCand, cols, 5);
            n++;
        }
    }
    setCtlText(hSellPick, "请在左侧候选表中选择药品");
    setCtlText(hSellAmt, "应收金额：—");
    setCtlText(hSellQty, "");
    if (n == 0) {
        setStatus("没有找到匹配的药品，请更换关键字。");
    } else {
        char buf[128];
        snprintf(buf, sizeof(buf), "共找到 %d 种候选药品，请点击选择。", n);
        setStatus(buf);
    }
}

/* 函数名称：sellRefreshAmount
 * 功能描述：根据当前选中药品与输入数量，实时计算应收金额。
 * 参数说明：无
 * 返回值  ：无 */
static void sellRefreshAmount(void)
{
    char buf[128];                          /* 显示文本 */
    int qty;                                /* 购买数量 */
    if (g_sellSel == NULL) {
        setCtlText(hSellAmt, "应收金额：—");
        return;
    }
    qty = getCtlInt(hSellQty, 0);
    if (qty < 1) {
        setCtlText(hSellAmt, "应收金额：—");
        return;
    }
    snprintf(buf, sizeof(buf), "应收金额：%s 元", yuan(g_sellSel->price * qty));
    setCtlText(hSellAmt, buf);
}

/* 函数名称：buildReceipt
 * 功能描述：拼装一张 ASCII 边框的销售小票文本。
 * 参数说明：out —— 输出缓冲区；size —— 缓冲区大小；d —— 售出药品；
 *            qty —— 数量；amount —— 金额；no —— 单号；timeStr —— 销售时间
 * 返回值  ：无 */
static void buildReceipt(char *out, int size, const Drug *d, int qty,
                         double amount, const char *no, const char *timeStr)
{
    snprintf(out, size,
        "===============================================\r\n"
        "                 药 房 销 售 小 票\r\n"
        "===============================================\r\n"
        "单号：%s\r\n"
        "时间：%s\r\n"
        "-----------------------------------------------\r\n"
        "药品：%s\r\n"
        "分类：%s          规格：%s\r\n"
        "货位：%s          单位：%s\r\n"
        "单价：%s 元      数量：%d %s\r\n"
        "应收金额：%s 元\r\n"
        "结余库存：%d %s        累计销量：%d %s\r\n"
        "-----------------------------------------------\r\n"
        "收银员：演示账号                    谢谢惠顾！\r\n"
        "===============================================\r\n",
        no, timeStr, d->name, d->category, d->spec, d->shelf, d->unit,
        yuan(d->price), qty, d->unit, yuan(amount), d->stock, d->unit,
        d->sold, d->unit);
}

/* 函数名称：doSellConfirm
 * 功能描述：校验数量后完成一次销售：扣库存、累加销量、追加流水、打印小票并写盘。
 * 参数说明：无
 * 返回值  ：无 */
static void doSellConfirm(void)
{
    int qty;                                /* 购买数量 */
    double amount;                          /* 应收金额 */
    char no[40];                            /* 销售单号 */
    char timeStr[MAX_DT];                   /* 销售时间 */
    char receipt[2048];                     /* 小票文本 */
    SaleRecord *r;                          /* 新增流水结点 */
    char msg[256];                          /* 提示文本 */

    if (g_sellSel == NULL) {
        msgBox("请先在左侧候选表中点击选择要销售的药品。", MB_ICONINFORMATION);
        return;
    }
    qty = getCtlInt(hSellQty, 0);
    if (qty < 1) {
        msgBox("请输入正确的购买数量（大于 0 的整数）。", MB_ICONWARNING);
        return;
    }
    if (qty > g_sellSel->stock) {
        snprintf(msg, sizeof(msg),
                 "库存不足！%s 当前库存为 %d %s，本次购买 %d %s，请减少数量或先补货。",
                 g_sellSel->name, g_sellSel->stock, g_sellSel->unit, qty, g_sellSel->unit);
        msgBox(msg, MB_ICONWARNING);
        setStatus("销售被拦截：库存不足。");
        return;
    }
    amount = g_sellSel->price * qty;
    nextSaleNo(no, sizeof(no));
    nowString(timeStr, sizeof(timeStr));

    r = (SaleRecord *)calloc(1, sizeof(SaleRecord));
    if (r == NULL) {
        msgBox("内存不足，无法完成本次销售。", MB_ICONERROR);
        return;
    }
    copyStr(r->drugName, sizeof(r->drugName), g_sellSel->name);
    copyStr(r->category, sizeof(r->category), g_sellSel->category);
    r->qty = qty;
    r->amount = amount;
    copyStr(r->dateTime, sizeof(r->dateTime), timeStr);
    if (g_saleHead == NULL) {
        g_saleHead = r;
    } else {
        SaleRecord *q = g_saleHead;         /* 遍历指针 */
        while (q->next != NULL) {
            q = q->next;
        }
        q->next = r;
    }

    g_sellSel->stock -= qty;
    g_sellSel->sold += qty;
    buildReceipt(receipt, sizeof(receipt), g_sellSel, qty, amount, no, timeStr);
    SetWindowTextW(hSellReceipt, W(receipt));

    snprintf(msg, sizeof(msg), "销售成功：%s  %d %s，应收 %s 元，单号 %s。",
             g_sellSel->name, qty, g_sellSel->unit, yuan(amount), no);
    saveAllAndRefresh();
    setStatus(msg);

    {
        char pick[256];                     /* 选中药品信息 */
        snprintf(pick, sizeof(pick), "已选：%s（编号 %d）\r\n单价 %s 元 ｜ 结余库存 %d %s",
                 g_sellSel->name, g_sellSel->id, yuan(g_sellSel->price),
                 g_sellSel->stock, g_sellSel->unit);
        setCtlText(hSellPick, pick);
    }
    setCtlText(hSellQty, "1");
    sellRefreshAmount();
    {
        int soldId = g_sellSel->id;         /* 先记住刚售出药品的编号 */
        int i, cnt;                         /* 循环变量与候选条数 */
        fillCand(NULL);                     /* 刷新候选表会重置 g_sellSel */
        cnt = ListView_GetItemCount(hSellCand);
        for (i = 0; i < cnt; i++) {
            char idBuf[32];
            lvCell(hSellCand, i, 0, idBuf, sizeof(idBuf));
            if (atoi(idBuf) == soldId) {
                ListView_SetItemState(hSellCand, i, LVIS_SELECTED | LVIS_FOCUSED,
                                      LVIS_SELECTED | LVIS_FOCUSED);
                break;
            }
        }
    }
}

/* 函数名称：doExportReport
 * 功能描述：把四张统计报表写入「销售统计报表.txt」。
 * 参数说明：无
 * 返回值  ：无 */
static void doExportReport(void)
{
    char nameAnsi[64];                      /* 文件名的 ANSI 形式 */
    char path[MAX_PATHBUF];                 /* 完整路径 */
    FILE *fp;                               /* 报表文件 */
    char today[MAX_DATE];                   /* 生成日期 */
    char now[MAX_DT];                       /* 生成时间 */
    SumItem *arr = NULL;                    /* 聚合数组 */
    int n = 0, i;                           /* 元素个数与计数器 */
    int times = 0;                          /* 销售笔数 */
    long qty = 0;                           /* 销售数量 */
    double amt = 0.0;                       /* 销售金额 */
    char msg[512];                          /* 提示文本 */

    utf8ToAnsi("销售统计报表.txt", nameAnsi, sizeof(nameAnsi));
    buildPath(path, sizeof(path), nameAnsi);
    fp = fopen(path, "w");
    if (fp == NULL) {
        msgBox("导出失败：无法创建报表文件，请检查程序所在目录的写权限。", MB_ICONERROR);
        return;
    }
    todayString(today, sizeof(today));
    nowString(now, sizeof(now));
    calcSalesTotal(&times, &qty, &amt);

    fprintf(fp, "==============================================================\n");
    fprintf(fp, "                    药 房 销 售 统 计 报 表\n");
    fprintf(fp, "==============================================================\n");
    fprintf(fp, "生成时间：%s\n", now);
    fprintf(fp, "数据来源：sales.txt（销售流水） / drugs.txt（药品档案）\n");
    fprintf(fp, "统计日期：%s\n\n", today);

    fprintf(fp, "【一、销售总览】\n");
    fprintf(fp, "--------------------------------------------------------------\n");
    fprintf(fp, "销售笔数      ：%d 笔\n", times);
    fprintf(fp, "合计销售数量  ：%ld 件\n", qty);
    fprintf(fp, "合计销售金额  ：%s 元\n", yuan(amt));
    fprintf(fp, "客单价        ：%s 元\n", yuan(times > 0 ? amt / times : 0.0));
    fprintf(fp, "每笔平均件数  ：%.2f 件\n", times > 0 ? (double)qty / times : 0.0);
    fprintf(fp, "当前在库品种  ：%d 种\n", g_statKinds);
    fprintf(fp, "当前库存总量  ：%d 件\n", g_statStock);
    fprintf(fp, "库存预警品种  ：%d 种\n", g_statWarn);
    fprintf(fp, "临期/过期品种 ：%d 种（阈值 %d 天）\n\n", g_statNear, g_nearDays);

    fprintf(fp, "【二、按功能分类统计】\n");
    fprintf(fp, "--------------------------------------------------------------\n");
    fprintf(fp, "%-14s %8s %14s %8s %8s\n", "功能分类", "销量(件)", "销售额(元)", "笔数", "占比");
    n = aggSales(1, &arr);
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByAmountDesc);
    for (i = 0; i < n; i++) {
        fprintf(fp, "%-14s %8d %14s %8d %7.1f%%\n", arr[i].key, arr[i].qty,
                yuan(arr[i].amount), arr[i].times,
                amt > 0 ? arr[i].amount * 100.0 / amt : 0.0);
    }
    free(arr);
    arr = NULL;

    fprintf(fp, "\n【三、按药品销量排行（前 10 名）】\n");
    fprintf(fp, "--------------------------------------------------------------\n");
    fprintf(fp, "%-4s %-18s %-10s %8s %14s %8s\n", "排名", "药品名称", "功能分类", "销量", "销售额(元)", "笔数");
    n = aggSales(2, &arr);
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByQtyDesc);
    for (i = 0; i < n && i < 10; i++) {
        fprintf(fp, "%-4d %-18s %-10s %8d %14s %8d\n", i + 1, arr[i].key,
                categoryOfNameLocal(arr[i].key), arr[i].qty, yuan(arr[i].amount), arr[i].times);
    }
    free(arr);
    arr = NULL;

    fprintf(fp, "\n【四、按月份趋势（含环比）】\n");
    fprintf(fp, "--------------------------------------------------------------\n");
    fprintf(fp, "%-10s %8s %14s %8s %10s\n", "月份", "销量(件)", "销售额(元)", "笔数", "环比");
    n = aggSales(3, &arr);
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByKeyAsc);
    for (i = 0; i < n; i++) {
        if (i == 0) {
            fprintf(fp, "%-10s %8d %14s %8d %10s\n", arr[i].key, arr[i].qty,
                    yuan(arr[i].amount), arr[i].times, "—");
        } else {
            double rate = arr[i - 1].amount > 0.0
                        ? (arr[i].amount - arr[i - 1].amount) * 100.0 / arr[i - 1].amount
                        : 0.0;
            fprintf(fp, "%-10s %8d %14s %8d %9.1f%%\n", arr[i].key, arr[i].qty,
                    yuan(arr[i].amount), arr[i].times, rate);
        }
    }
    free(arr);
    fprintf(fp, "\n==============================================================\n");
    fprintf(fp, "报表结束。本报表由药房销售管理系统（图形界面版）自动生成。\n");
    fclose(fp);

    snprintf(msg, sizeof(msg), "报表已导出到：\r\n%s", path);
    {
        char showPath[MAX_PATHBUF * 2];     /* UTF-8 形式的路径 */
        ansiToUtf8(path, showPath, sizeof(showPath));
        snprintf(msg, sizeof(msg), "报表已导出到：\r\n%s", showPath);
    }
    msgBox(msg, MB_ICONINFORMATION);
    setStatus("报表导出成功：销售统计报表.txt");
}

/*======================= 第五部分：总览页绘制 ========================*/

/* 函数名称：drawCard
 * 功能描述：绘制一张指标卡片（圆角矩形 + 标题 + 数值）。
 * 参数说明：dc —— 设备上下文；x、y、w、h —— 卡片位置尺寸；
 *            title —— 卡片标题；value —— 指标值；accent —— 强调色
 * 返回值  ：无 */
static void drawCard(HDC dc, int x, int y, int w, int h, const char *title,
                     const char *value, COLORREF accent)
{
    HRGN rgn = CreateRoundRectRgn(x, y, x + w, y + h, 14, 14); /* 圆角区域 */
    HBRUSH br = CreateSolidBrush(RGB(255, 255, 255));          /* 卡片底色 */
    HPEN pen = CreatePen(PS_SOLID, 1, RGB(222, 228, 238));     /* 卡片边框 */
    HGDIOBJ oldBr = SelectObject(dc, br);
    HGDIOBJ oldPen = SelectObject(dc, pen);
    RECT rcText;                                                /* 文本区域 */
    RECT rcBar;                                                 /* 左侧色条 */

    FillRgn(dc, rgn, br);
    SelectObject(dc, GetStockObject(NULL_BRUSH));
    RoundRect(dc, x, y, x + w, y + h, 14, 14);

    SelectObject(dc, br);
    SetRect(&rcBar, x + 1, y + 12, x + 5, y + h - 12);
    {
        HBRUSH brBar = CreateSolidBrush(accent);   /* 左侧色条画刷 */
        FillRect(dc, &rcBar, brBar);
        DeleteObject(brBar);
    }

    SetBkMode(dc, TRANSPARENT);
    SelectObject(dc, g_fontSmall);
    SetTextColor(dc, RGB(108, 118, 134));
    SetRect(&rcText, x + 16, y + 14, x + w - 10, y + 36);
    DrawTextW(dc, W(title), -1, &rcText, DT_LEFT | DT_SINGLELINE | DT_END_ELLIPSIS);

    SelectObject(dc, g_fontCard);
    SetTextColor(dc, accent);
    SetRect(&rcText, x + 16, y + 42, x + w - 10, y + h - 8);
    DrawTextW(dc, W(value), -1, &rcText, DT_LEFT | DT_SINGLELINE | DT_END_ELLIPSIS);

    SelectObject(dc, oldPen);
    SelectObject(dc, oldBr);
    DeleteObject(pen);
    DeleteObject(br);
    DeleteObject(rgn);
}

/* 函数名称：paintOverview
 * 功能描述：绘制总览页的 6 张经营指标卡片。
 * 参数说明：h —— 总览页窗口
 * 返回值  ：无 */
static void paintOverview(HWND h)
{
    HDC dc = GetDC(h);                      /* 页面设备上下文 */
    int cardW = 148;                        /* 卡片宽度 */
    int cardH = 104;                        /* 卡片高度 */
    int gap = 12;                           /* 卡片间距 */
    int x0 = 14, y0 = 74;                   /* 起始坐标 */
    int i;                                  /* 卡片下标 */
    char buf[6][64];                        /* 各卡片数值文本 */
    static const char *titles[6] = {
        "药品品种", "库存总量(件)", "库存预警(种)", "临期/过期(种)", "销售笔数", "销售金额(元)"
    };
    COLORREF colors[6];                     /* 各卡片强调色 */

    FillRect(dc, &(RECT){ 0, 0, PAGE_W, PAGE_H }, g_brPage);

    snprintf(buf[0], sizeof(buf[0]), "%d", g_statKinds);
    snprintf(buf[1], sizeof(buf[1]), "%d", g_statStock);
    snprintf(buf[2], sizeof(buf[2]), "%d", g_statWarn);
    snprintf(buf[3], sizeof(buf[3]), "%d", g_statNear);
    snprintf(buf[4], sizeof(buf[4]), "%d", g_statTimes);
    snprintf(buf[5], sizeof(buf[5]), "%s", yuan(g_statAmt));

    colors[0] = RGB(40, 96, 200);
    colors[1] = RGB(20, 140, 120);
    colors[2] = RGB(196, 96, 24);
    colors[3] = RGB(180, 52, 60);
    colors[4] = RGB(96, 72, 180);
    colors[5] = RGB(150, 40, 120);

    for (i = 0; i < 6; i++) {
        int x = x0 + i * (cardW + gap);
        drawCard(dc, x, y0, cardW, cardH, titles[i], buf[i], colors[i]);
    }
    ReleaseDC(h, dc);
}

/*======================= 第六部分：命令与通知处理 ====================*/

/* 函数名称：onCommand
 * 功能描述：处理按钮点击、下拉框选择与导航切换等命令消息。
 * 参数说明：hwnd —— 主窗口；id —— 控件编号；code —— 通知码；ctl —— 控件句柄
 * 返回值  ：无 */
static void onCommand(HWND hwnd, WORD id, WORD code, HWND ctl)
{
    (void)hwnd;
    (void)ctl;

    if (id == ID_NAV && code == LBN_SELCHANGE) {
        int sel = (int)SendMessageW(g_hNav, LB_GETCURSEL, 0, 0);
        showPage(sel);
        return;
    }
    if (id == ID_CB_QMODE && code == CBN_SELCHANGE) {
        int mode = (int)SendMessageW(hQueryMode, CB_GETCURSEL, 0, 0);
        if (mode == 1) {
            /* 分类查询：把已有分类填入关键字并提示 */
            Drug *p = g_drugHead;           /* 遍历指针 */
            char cats[600];                 /* 分类拼接文本 */
            cats[0] = '\0';
            for (; p != NULL; p = p->next) {
                if (strstr(cats, p->category) == NULL) {
                    if (cats[0] != '\0') {
                        strncat(cats, " / ", sizeof(cats) - strlen(cats) - 1);
                    }
                    strncat(cats, p->category, sizeof(cats) - strlen(cats) - 1);
                }
            }
            setStatus(cats);
        }
        fillQuery();
        return;
    }
    if (id == ID_CB_RMODE && code == CBN_SELCHANGE) {
        fillReport();
        return;
    }
    if (id == ID_E_SQTY && code == EN_CHANGE) {
        sellRefreshAmount();
        return;
    }

    switch (id) {
    case ID_BTN_ARCH_SYNC:
        loadConfig();
        freeDrugs();
        freeSales();
        loadDrugs();
        loadSales();
        refreshAll();
        setStatus("已从数据文件重新载入全部档案与流水。");
        break;
    case ID_BTN_ARCH_SAVE:
        saveDrugs();
        saveSales();
        setStatus("药品档案与销售流水已保存到文件。");
        break;
    case ID_BTN_ARCH_ALL:
        fillArch();
        break;
    case IDB_ADD + 40: {                    /* 保存新增药品 */
        Drug tmp;                           /* 新药品结构 */
        char err[256];                      /* 出错信息 */
        Drug *p;                            /* 重名检查指针 */
        int dup = 0;                        /* 是否重名 */
        if (!collectForm(hAddForm, hAddCat, &tmp, err)) {
            setCtlText(GetDlgItem(g_hPage[2], IDB_ADD + 43), err);
            setStatus(err);
            return;
        }
        for (p = g_drugHead; p != NULL; p = p->next) {
            if (strcmp(p->name, tmp.name) == 0) {
                dup = 1;
                break;
            }
        }
        if (dup) {
            snprintf(err, sizeof(err), "已存在同名药品「%s」，请勿重复入库。", tmp.name);
            setCtlText(GetDlgItem(g_hPage[2], IDB_ADD + 43), err);
            setStatus(err);
            return;
        }
        {
            Drug *d = (Drug *)calloc(1, sizeof(Drug)); /* 新结点 */
            if (d == NULL) {
                msgBox("内存不足，无法新增药品。", MB_ICONERROR);
                return;
            }
            *d = tmp;
            d->id = g_seqId++;
            d->sold = 0;
            d->next = NULL;
            appendDrug(d);
            saveAllAndRefresh();
            fillAddCat();
            {
                char info[256];
                snprintf(info, sizeof(info), "新增成功：编号 %d ｜ %s ｜ 库存 %d %s ｜ 单价 %s 元。",
                         d->id, d->name, d->stock, d->unit, yuan(d->price));
                setCtlText(GetDlgItem(g_hPage[2], IDB_ADD + 42), info);
                setStatus(info);
            }
            resetAddForm();
        }
        break;
    }
    case IDB_ADD + 41:
        resetAddForm();
        setStatus("表单已重置。");
        break;
    case ID_BTN_QGO:
        fillQuery();
        break;
    case ID_BTN_QRESET:
        SendMessageW(hQueryMode, CB_SETCURSEL, 3, 0);
        setCtlText(hQueryKey, "");
        fillQuery();
        break;
    case IDB_EDIT + 30: {                   /* 查找待修改药品 */
        char buf[32];                       /* 编号文本 */
        int want;                           /* 编号 */
        Drug *d;                            /* 目标药品 */
        getCtlText(hEditId, buf, sizeof(buf));
        want = atoi(buf);
        d = findDrugById(want);
        if (d == NULL) {
            setCtlText(hEditInfo, "未找到该编号的药品，请核对后重新输入。");
            setStatus("未找到指定编号的药品。");
        } else {
            showEditDrug(d);
            setStatus("已定位到药品，可在下方修改字段后保存。");
        }
        break;
    }
    case IDB_EDIT + 32: {                   /* 保存修改 */
        Drug tmp;                           /* 修改后的数据 */
        char err[256];                      /* 出错信息 */
        Drug *p;                            /* 重名检查指针 */
        if (g_editSel == NULL) {
            msgBox("请先输入编号并点击「查找」定位要修改的药品。", MB_ICONINFORMATION);
            return;
        }
        if (!collectForm(hEditForm, hEditCat, &tmp, err)) {
            setCtlText(GetDlgItem(g_hPage[4], IDB_EDIT + 35), err);
            setStatus(err);
            return;
        }
        for (p = g_drugHead; p != NULL; p = p->next) {
            if (p != g_editSel && strcmp(p->name, tmp.name) == 0) {
                snprintf(err, sizeof(err), "与其他药品重名：「%s」，请修改名称。", tmp.name);
                setCtlText(GetDlgItem(g_hPage[4], IDB_EDIT + 35), err);
                setStatus(err);
                return;
            }
        }
        copyStr(g_editSel->name, sizeof(g_editSel->name), tmp.name);
        copyStr(g_editSel->category, sizeof(g_editSel->category), tmp.category);
        copyStr(g_editSel->spec, sizeof(g_editSel->spec), tmp.spec);
        copyStr(g_editSel->unit, sizeof(g_editSel->unit), tmp.unit);
        copyStr(g_editSel->produceDate, sizeof(g_editSel->produceDate), tmp.produceDate);
        copyStr(g_editSel->shelf, sizeof(g_editSel->shelf), tmp.shelf);
        g_editSel->price = tmp.price;
        g_editSel->stock = tmp.stock;
        g_editSel->lowLimit = tmp.lowLimit;
        g_editSel->validMonths = tmp.validMonths;
        saveAllAndRefresh();
        showEditDrug(g_editSel);
        setCtlText(GetDlgItem(g_hPage[4], IDB_EDIT + 35), "修改已保存并写回数据文件。");
        setStatus("修改已保存。");
        break;
    }
    case IDB_EDIT + 33: {                   /* 删除药品 */
        char ask[256];                      /* 确认文本 */
        if (g_editSel == NULL) {
            msgBox("请先输入编号并点击「查找」定位要删除的药品。", MB_ICONINFORMATION);
            return;
        }
        snprintf(ask, sizeof(ask),
                 "确定要删除编号 %d 的「%s」吗？\r\n\r\n删除后该药品将从档案中移除，历史销售流水仍会保留。",
                 g_editSel->id, g_editSel->name);
        if (!askYes(ask)) {
            setStatus("已取消删除。");
            return;
        }
        {
            Drug *p = g_drugHead;           /* 遍历指针 */
            Drug *prev = NULL;              /* 前驱指针 */
            while (p != NULL && p != g_editSel) {
                prev = p;
                p = p->next;
            }
            if (p == NULL) {
                setStatus("目标药品已不存在。");
                resetEditForm();
                return;
            }
            if (prev == NULL) {
                g_drugHead = p->next;
            } else {
                prev->next = p->next;
            }
            g_editSel = NULL;
            free(p);
        }
        saveAllAndRefresh();
        resetEditForm();
        setCtlText(hEditId, "");
        setStatus("药品已删除，数据文件已更新。");
        break;
    }
    case IDB_EDIT + 34:
        setCtlText(hEditId, "");
        resetEditForm();
        setStatus("表单已清空。");
        break;
    case ID_BTN_NEARGO: {
        int days = getCtlInt(hNearDays, g_nearDays);
        if (days < 1 || days > 3650) {
            msgBox("临期阈值应为 1 ~ 3650 之间的整数天数。", MB_ICONWARNING);
            return;
        }
        g_nearDays = days;
        saveConfig();
        refreshOverview();
        setHeaderInfo();
        fillNear();
        setStatus("临期阈值已更新并写入 config.txt。");
        break;
    }
    case ID_BTN_WARNGO:
        fillWarn();
        setStatus("库存预警已刷新。");
        break;
    case ID_BTN_SFIND: {
        char key[MAX_NAME];                 /* 关键字 */
        getCtlText(hSellKey, key, sizeof(key));
        fillCand(key);
        break;
    }
    case ID_BTN_SSELL:
        doSellConfirm();
        break;
    case ID_BTN_RGO:
        fillReport();
        setStatus("报表已刷新。");
        break;
    case ID_BTN_REXPORT:
        doExportReport();
        break;
    default:
        break;
    }
}

/* 函数名称：onNotify
 * 功能描述：处理列表视图的通知消息（选中行变化、双击）。
 * 参数说明：hwnd —— 主窗口；nh —— 通知头
 * 返回值  ：无 */
static void onNotify(HWND hwnd, NMHDR *nh)
{
    (void)hwnd;
    if (nh->code == LVN_ITEMCHANGED && nh->idFrom == ID_LV_SCAND) {
        NMLISTVIEW *nm = (NMLISTVIEW *)nh;  /* 列表通知结构 */
        if ((nm->uNewState & LVIS_SELECTED) && !(nm->uOldState & LVIS_SELECTED)) {
            char idBuf[32];                 /* 编号文本 */
            lvCell(hSellCand, nm->iItem, 0, idBuf, sizeof(idBuf));
            g_sellSel = findDrugById(atoi(idBuf));
            if (g_sellSel != NULL) {
                char pick[256];             /* 选中提示 */
                snprintf(pick, sizeof(pick),
                         "已选：%s（编号 %d）\r\n单价 %s 元 ｜ 当前库存 %d %s",
                         g_sellSel->name, g_sellSel->id, yuan(g_sellSel->price),
                         g_sellSel->stock, g_sellSel->unit);
                setCtlText(hSellPick, pick);
                setCtlText(hSellQty, "1");
                sellRefreshAmount();
            }
        }
        return;
    }
    if (nh->code == NM_DBLCLK && nh->idFrom == ID_LV_ARCH) {
        int row = lvSel(hArchLv);
        if (row >= 0) {
            char idBuf[32];                 /* 编号文本 */
            Drug *d;                        /* 目标药品 */
            char exp[MAX_DATE];             /* 失效日期 */
            char detail[512];               /* 详情文本 */
            int left;                       /* 剩余天数 */
            lvCell(hArchLv, row, 0, idBuf, sizeof(idBuf));
            d = findDrugById(atoi(idBuf));
            if (d == NULL) {
                return;
            }
            expiryOf(d, exp, sizeof(exp));
            left = daysUntil(exp);
            snprintf(detail, sizeof(detail),
                "编号：%d\r\n名称：%s\r\n功能分类：%s\r\n规格：%s\r\n单位：%s\r\n单价：%s 元\r\n"
                "当前库存：%d %s\r\n累计销量：%d %s\r\n库存下限：%d\r\n生产日期：%s\r\n"
                "有效期：%d 个月\r\n失效日期：%s（剩余 %d 天）\r\n货位：%s",
                d->id, d->name, d->category, d->spec, d->unit, yuan(d->price),
                d->stock, d->unit, d->sold, d->unit, d->lowLimit, d->produceDate,
                d->validMonths, exp, left, d->shelf);
            msgBox(detail, MB_ICONINFORMATION);
        }
        return;
    }
}

/*======================= 第七部分：窗口过程与入口 ====================*/

/* 函数名称：MainProc
 * 功能描述：主窗口过程：创建界面、处理绘制、命令、通知与关闭。
 * 参数说明：标准窗口过程参数
 * 返回值  ：标准窗口过程返回值 */
static LRESULT CALLBACK MainProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp)
{
    switch (msg) {
    case WM_CREATE: {
        HDC dc = GetDC(hwnd);               /* 屏幕设备上下文，用于计算字体高度 */
        g_hMain = hwnd;                     /* 记录主窗口句柄 */
        int dpi = GetDeviceCaps(dc, LOGPIXELSY); /* 屏幕 DPI */
        int h14 = -MulDiv(10, dpi, 72);     /* 10 磅字号高度 */
        ReleaseDC(hwnd, dc);

        g_fontBase  = CreateFontW(h14, 0, 0, 0, FW_NORMAL, 0, 0, 0, DEFAULT_CHARSET,
                                  OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                                  DEFAULT_PITCH | FF_DONTCARE, L"微软雅黑");
        g_fontBold  = CreateFontW(h14, 0, 0, 0, FW_BOLD, 0, 0, 0, DEFAULT_CHARSET,
                                  OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY,
                                  DEFAULT_PITCH | FF_DONTCARE, L"微软雅黑");
        g_fontTitle = CreateFontW(-MulDiv(15, dpi, 72), 0, 0, 0, FW_BOLD, 0, 0, 0,
                                  DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                                  CLEARTYPE_QUALITY, DEFAULT_PITCH | FF_DONTCARE, L"微软雅黑");
        g_fontCard  = CreateFontW(-MulDiv(19, dpi, 72), 0, 0, 0, FW_BOLD, 0, 0, 0,
                                  DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                                  CLEARTYPE_QUALITY, DEFAULT_PITCH | FF_DONTCARE, L"微软雅黑");
        g_fontSmall = CreateFontW(-MulDiv(8, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0,
                                  DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                                  CLEARTYPE_QUALITY, DEFAULT_PITCH | FF_DONTCARE, L"微软雅黑");
        g_fontMono  = CreateFontW(-MulDiv(10, dpi, 72), 0, 0, 0, FW_NORMAL, 0, 0, 0,
                                  DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
                                  CLEARTYPE_QUALITY, FIXED_PITCH | FF_MODERN, L"Consolas");

        g_brPage = CreateSolidBrush(RGB(255, 255, 255));
        g_brWin  = CreateSolidBrush(RGB(242, 245, 250));
        g_brNav  = CreateSolidBrush(RGB(26, 38, 60));

        g_hHeader = CreateWindowExW(0, L"STATIC", L"",
                                    WS_CHILD | WS_VISIBLE | SS_LEFT | SS_NOPREFIX,
                                    14, 8, WIN_W - 28, 24, hwnd, NULL, g_hInst, NULL);
        SendMessageW(g_hHeader, WM_SETFONT, (WPARAM)g_fontTitle, TRUE);
        colorStatic(g_hHeader, RGB(24, 40, 72));

        g_hNav = CreateWindowExW(0, L"LISTBOX", L"",
                                 WS_CHILD | WS_VISIBLE | WS_VSCROLL | LBS_NOTIFY |
                                 LBS_OWNERDRAWFIXED | LBS_HASSTRINGS,
                                 0, HEADER_H, NAV_W, WIN_H - HEADER_H,
                                 hwnd, (HMENU)ID_NAV, g_hInst, NULL);
        SendMessageW(g_hNav, WM_SETFONT, (WPARAM)g_fontBase, TRUE);
        {
            static const WCHAR *items[PAGE_COUNT] = {
                L"① 系统总览", L"② 药品档案", L"③ 新增药品", L"④ 查询库存与销量",
                L"⑤ 修改 / 删除", L"⑥ 临期药品提醒", L"⑦ 库存预警与补货",
                L"⑧ 模拟销售（收银）", L"⑨ 销售统计报表"
            };
            int i;                          /* 循环计数器 */
            for (i = 0; i < PAGE_COUNT; i++) {
                SendMessageW(g_hNav, LB_ADDSTRING, 0, (LPARAM)items[i]);
            }
            SendMessageW(g_hNav, LB_SETITEMHEIGHT, 0, (LPARAM)44);
            SendMessageW(g_hNav, LB_SETCURSEL, 0, 0);
        }

        g_hStatus = CreateWindowExW(0, L"STATIC", L"就绪：数据已载入，可开始操作。",
                                    WS_CHILD | WS_VISIBLE | SS_LEFT | SS_NOPREFIX,
                                    PAGE_X, WIN_H - STATUS_H + 2, 566, 20,
                                    hwnd, NULL, g_hInst, NULL);
        SendMessageW(g_hStatus, WM_SETFONT, (WPARAM)g_fontSmall, TRUE);
        colorStatic(g_hStatus, RGB(70, 86, 110));
        {
            HWND hDir = CreateWindowExW(0, L"STATIC", L"",
                                        WS_CHILD | WS_VISIBLE | SS_RIGHT | SS_NOPREFIX,
                                        PAGE_X + 566, WIN_H - STATUS_H + 2, PAGE_W - 566, 20,
                                        hwnd, NULL, g_hInst, NULL);
            char dirText[700];              /* 「数据目录：…」文本 */
            SendMessageW(hDir, WM_SETFONT, (WPARAM)g_fontSmall, TRUE);
            colorStatic(hDir, RGB(120, 130, 146));
            snprintf(dirText, sizeof(dirText), "数据目录：%s", g_dataDirShow);
            SetWindowTextW(hDir, W(dirText));
        }

        createPages();
        refreshAll();
        setHeaderInfo();
        setStatus("数据已载入。左侧导航切换功能页，所有修改即时保存。");
        return 0;
    }
    case WM_DRAWITEM: {
        DRAWITEMSTRUCT *dis = (DRAWITEMSTRUCT *)lp; /* 绘制结构 */
        if (dis != NULL && dis->CtlID == ID_NAV && dis->itemID != (UINT)-1) {
            WCHAR text[128];                /* 导航项文本 */
            RECT rc = dis->rcItem;          /* 绘制矩形 */
            int sel = (dis->itemState & ODS_SELECTED) ? 1 : 0;
            HBRUSH br = CreateSolidBrush(sel ? RGB(46, 104, 200) : RGB(26, 38, 60));
            FillRect(dis->hDC, &dis->rcItem, br);
            DeleteObject(br);
            text[0] = L'\0';
            SendMessageW(g_hNav, LB_GETTEXT, (WPARAM)dis->itemID, (LPARAM)text);
            SetBkMode(dis->hDC, TRANSPARENT);
            SetTextColor(dis->hDC, sel ? RGB(255, 255, 255) : RGB(206, 216, 232));
            SelectObject(dis->hDC, g_fontBase);
            rc.left += 18;
            DrawTextW(dis->hDC, text, -1, &rc, DT_LEFT | DT_VCENTER | DT_SINGLELINE);
            return TRUE;
        }
        break;
    }
    case WM_CTLCOLORSTATIC: {
        HDC dc = (HDC)wp;                   /* 控件设备上下文 */
        int i;                              /* 循环计数器 */
        SetBkMode(dc, TRANSPARENT);
        SetTextColor(dc, RGB(52, 62, 80));
        for (i = 0; i < g_colorCount; i++) {
            if (g_colors[i].h == (HWND)lp) {
                SetTextColor(dc, g_colors[i].color);
                break;
            }
        }
        return (LRESULT)g_brWin;
    }
    case WM_CTLCOLORLISTBOX: {
        HDC dc = (HDC)wp;                   /* 列表框设备上下文 */
        SetBkColor(dc, RGB(26, 38, 60));
        return (LRESULT)g_brNav;
    }
    case WM_COMMAND:
        onCommand(hwnd, LOWORD(wp), HIWORD(wp), (HWND)lp);
        return 0;
    case WM_NOTIFY:
        onNotify(hwnd, (NMHDR *)lp);
        return 0;
    case WM_GETMINMAXINFO: {
        MINMAXINFO *mm = (MINMAXINFO *)lp;  /* 尺寸限制结构 */
        mm->ptMinTrackSize.x = WIN_W + 16;
        mm->ptMinTrackSize.y = WIN_H + 39;
        mm->ptMaxTrackSize.x = WIN_W + 16;
        mm->ptMaxTrackSize.y = WIN_H + 39;
        return 0;
    }
    case WM_CLOSE:
        saveDrugs();
        saveSales();
        saveConfig();
        DestroyWindow(hwnd);
        return 0;
    case WM_DESTROY:
        PostQuitMessage(0);
        return 0;
    default:
        break;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

/* 函数名称：PageProc
 * 功能描述：内容页窗口过程：负责背景填充、总览页卡片绘制与子控件配色。
 * 参数说明：标准窗口过程参数
 * 返回值  ：标准窗口过程返回值 */
static LRESULT CALLBACK PageProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp)
{
    switch (msg) {
    case WM_ERASEBKGND: {
        RECT rc;                            /* 客户区矩形 */
        GetClientRect(hwnd, &rc);
        FillRect((HDC)wp, &rc, g_brPage);
        return 1;
    }
    case WM_PAINT: {
        PAINTSTRUCT ps;                     /* 绘制结构 */
        RECT rc;                            /* 客户区矩形 */
        HDC dc = BeginPaint(hwnd, &ps);
        GetClientRect(hwnd, &rc);
        FillRect(dc, &rc, g_brPage);
        if (GetWindowLongPtrW(hwnd, GWLP_USERDATA) == 0) {
            paintOverview(hwnd);
        } else {
            HPEN pen = CreatePen(PS_SOLID, 1, RGB(228, 233, 242));
            HGDIOBJ old = SelectObject(dc, pen);
            MoveToEx(dc, 14, 58, NULL);
            LineTo(dc, rc.right - 14, 58);
            SelectObject(dc, old);
            DeleteObject(pen);
        }
        EndPaint(hwnd, &ps);
        return 0;
    }
    case WM_CTLCOLORSTATIC: {
        HDC dc = (HDC)wp;                   /* 控件设备上下文 */
        int i;                              /* 循环计数器 */
        SetBkMode(dc, TRANSPARENT);
        SetTextColor(dc, RGB(52, 62, 80));
        for (i = 0; i < g_colorCount; i++) {
            if (g_colors[i].h == (HWND)lp) {
                SetTextColor(dc, g_colors[i].color);
                break;
            }
        }
        return (LRESULT)g_brPage;
    }
    case WM_CTLCOLORBTN: {
        HDC dc = (HDC)wp;                   /* 按钮设备上下文 */
        SetBkMode(dc, TRANSPARENT);
        return (LRESULT)g_brPage;
    }
    case WM_COMMAND:
        onCommand(GetParent(hwnd), LOWORD(wp), HIWORD(wp), (HWND)lp);
        return 0;
    case WM_NOTIFY:
        onNotify(GetParent(hwnd), (NMHDR *)lp);
        return 0;
    default:
        break;
    }
    return DefWindowProcW(hwnd, msg, wp, lp);
}

/* 函数名称：dumpSelfTest
 * 功能描述：无界面自测：把关键统计写入 gui_selftest.txt，用于自动化验证。
 * 参数说明：无
 * 返回值  ：无 */
static void dumpSelfTest(void)
{
    char path[MAX_PATHBUF];                 /* 输出文件路径 */
    char nameAnsi[64];                      /* 文件名的 ANSI 形式 */
    FILE *fp;                               /* 输出文件 */
    SumItem *arr = NULL;                    /* 聚合数组 */
    int n, i;                               /* 元素个数与计数器 */
    Drug *p;                                /* 遍历指针 */

    utf8ToAnsi("gui_selftest.txt", nameAnsi, sizeof(nameAnsi));
    buildPath(path, sizeof(path), nameAnsi);
    fp = fopen(path, "w");
    if (fp == NULL) {
        return;
    }
    refreshOverview();
    fprintf(fp, "kinds=%d\n", g_statKinds);
    fprintf(fp, "stock=%d\n", g_statStock);
    fprintf(fp, "warn=%d\n", g_statWarn);
    fprintf(fp, "near=%d\n", g_statNear);
    fprintf(fp, "times=%d\n", g_statTimes);
    fprintf(fp, "qty=%ld\n", g_statQty);
    fprintf(fp, "amount=%.2f\n", g_statAmt);
    for (p = g_drugHead; p != NULL && p->id <= 3; p = p->next) {
        fprintf(fp, "drug=%d|%s|%s|%.2f|%d|%d|%d\n", p->id, p->name, p->category,
                p->price, p->stock, p->sold, p->lowLimit);
    }
    n = aggSales(1, &arr);
    qsort(arr, (size_t)n, sizeof(SumItem), cmpSumByAmountDesc);
    for (i = 0; i < n && i < 3; i++) {
        fprintf(fp, "cat=%s|%d|%.2f|%d\n", arr[i].key, arr[i].qty, arr[i].amount, arr[i].times);
    }
    free(arr);
    fprintf(fp, "dataDir=%s\n", g_dataDirShow);
    fclose(fp);
}

/* 函数名称：saveWindowBmp
 * 功能描述：把窗口当前画面（含全部子控件）抓取为 24 位 BMP 文件，供自动化截图核查界面。
 * 参数说明：hwnd    —— 目标窗口句柄
 *           ansiPath—— 输出文件路径（ANSI 编码，与本程序数据目录一致）
 * 返回值  ：1 表示保存成功，0 表示失败 */
static int saveWindowBmp(HWND hwnd, const char *ansiPath)
{
    RECT rc;                                /* 窗口矩形 */
    int w, h, stride, y;                    /* 宽、高、行字节数、行号 */
    HDC hdcScreen, hdcMem;                  /* 屏幕与内存设备上下文 */
    HBITMAP hbm, hOld;                      /* 位图与旧位图 */
    BITMAPINFO bi;                          /* 位图信息 */
    BITMAPFILEHEADER fh;                    /* 文件头 */
    BITMAPINFOHEADER ih;                    /* 信息头 */
    unsigned char *pix = NULL;              /* 像素缓冲 */
    FILE *fp;                               /* 输出文件 */
    int ok = 0;                             /* 结果标志 */

    GetWindowRect(hwnd, &rc);
    w = rc.right - rc.left;
    h = rc.bottom - rc.top;
    if (w <= 0 || h <= 0) {
        return 0;
    }
    stride = ((w * 3 + 3) / 4) * 4;
    pix = (unsigned char *)malloc((size_t)stride * (size_t)h);
    if (pix == NULL) {
        return 0;
    }
    hdcScreen = GetDC(NULL);
    hdcMem = CreateCompatibleDC(hdcScreen);
    hbm = CreateCompatibleBitmap(hdcScreen, w, h);
    hOld = (HBITMAP)SelectObject(hdcMem, hbm);
    if (!PrintWindow(hwnd, hdcMem, 0)) {
        BitBlt(hdcMem, 0, 0, w, h, hdcScreen, rc.left, rc.top, SRCCOPY | CAPTUREBLT);
    }
    memset(&bi, 0, sizeof(bi));
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bi.bmiHeader.biWidth = w;
    bi.bmiHeader.biHeight = -h;
    bi.bmiHeader.biPlanes = 1;
    bi.bmiHeader.biBitCount = 24;
    bi.bmiHeader.biCompression = BI_RGB;
    if (GetDIBits(hdcMem, hbm, 0, (UINT)h, pix, &bi, DIB_RGB_COLORS) != 0) {
        fp = fopen(ansiPath, "wb");
        if (fp != NULL) {
            memset(&fh, 0, sizeof(fh));
            fh.bfType = 0x4D42;
            fh.bfOffBits = (DWORD)(sizeof(BITMAPFILEHEADER) + sizeof(BITMAPINFOHEADER));
            fh.bfSize = fh.bfOffBits + (DWORD)stride * (DWORD)h;
            ih = bi.bmiHeader;
            fwrite(&fh, sizeof(fh), 1, fp);
            fwrite(&ih, sizeof(ih), 1, fp);
            for (y = 0; y < h; y++) {
                fwrite(pix + (size_t)y * (size_t)stride, (size_t)stride, 1, fp);
            }
            fclose(fp);
            ok = 1;
        }
    }
    SelectObject(hdcMem, hOld);
    DeleteObject(hbm);
    DeleteDC(hdcMem);
    ReleaseDC(NULL, hdcScreen);
    free(pix);
    return ok;
}

/*=========================== 自动化联调 ===========================*/
/* 函数名称：uiChk
 * 功能描述：把一条联调检查结果写入日志文件。
 * 参数说明：log —— 日志文件；name —— 检查项名称；ok —— 1 表示通过；
 *            detail —— 附加说明，可为 NULL
 * 返回值  ：1 表示通过，0 表示失败 */
static int uiChk(FILE *log, const char *name, int ok, const char *detail)
{
    if (log != NULL) {
        fprintf(log, "%s %s%s%s\n", ok ? "[PASS]" : "[FAIL]", name,
                (detail != NULL && detail[0] != '\0') ? " | " : "",
                (detail != NULL) ? detail : "");
        fflush(log);
    }
    return ok;
}

/* 函数名称：saleCount
 * 功能描述：统计销售流水链表的记录条数。
 * 参数说明：无
 * 返回值  ：流水条数 */
static int saleCount(void)
{
    int n = 0;                              /* 计数器 */
    SaleRecord *p = g_saleHead;             /* 遍历指针 */
    for (; p != NULL; p = p->next) {
        n++;
    }
    return n;
}

/* 函数名称：fileHasText
 * 功能描述：判断数据文件是否包含指定文本（用于验证落库）。
 * 参数说明：name —— 文件名；needle —— 待查找文本
 * 返回值  ：1 表示包含，0 表示不包含或读取失败 */
static int fileHasText(const char *name, const char *needle)
{
    char path[MAX_PATHBUF];                 /* 文件完整路径 */
    FILE *fp;                               /* 文件指针 */
    char buf[8192];                         /* 读取缓冲 */
    size_t n;                               /* 实际读入字节数 */
    int hit = 0;                            /* 是否命中 */

    buildPath(path, sizeof(path), name);
    fp = fopen(path, "rb");
    if (fp == NULL) {
        return 0;
    }
    n = fread(buf, 1, sizeof(buf) - 1, fp);
    buf[n] = '\0';
    fclose(fp);
    if (strstr(buf, needle) != NULL) {
        hit = 1;
    }
    return hit;
}

/* 函数名称：uiSelfTest
 * 功能描述：在真实窗口上驱动各页控件完成一轮业务联调：
 *            新增 → 查询 → 销售 → 修改 → 预警 → 删除 → 重载 → 导出。
 *            结果写入 gui_uitest.txt，便于回归比对。
 * 参数说明：无
 * 返回值  ：0 表示全部检查通过，1 表示存在失败项 */
static int uiSelfTest(void)
{
    FILE *log;                              /* 联调日志 */
    char path[MAX_PATHBUF];                 /* 日志完整路径 */
    char buf[512];                          /* 通用文本缓冲 */
    char note[512];                         /* 检查项附加说明 */
    int pass = 0;                           /* 通过项数 */
    int total = 0;                          /* 检查项总数 */
    int before = 0;                         /* 操作前的数量 */
    int idNew = 0;                          /* 新增药品的编号 */
    Drug *d;                                /* 目标药品指针 */

    buildPath(path, sizeof(path), "gui_uitest.txt");
    log = fopen(path, "w");
    if (log != NULL) {
        fprintf(log, "药房销售管理系统 图形界面自动化联调\n");
        fprintf(log, "数据目录：%s\n\n", g_dataDirShow);
    }

    /* ---------- 1. 新增药品：合法数据 ---------- */
    before = countDrugs();
    showPage(2);
    resetAddForm();
    setCtlText(hAddForm[F_NAME], "999感冒灵颗粒");
    setCtlText(hAddCat, "感冒用药");
    setCtlText(hAddForm[F_SPEC], "10g*9袋");
    setCtlText(hAddForm[F_UNIT], "盒");
    setCtlText(hAddForm[F_PRICE], "18.50");
    setCtlText(hAddForm[F_STOCK], "60");
    setCtlText(hAddForm[F_LOW], "20");
    setCtlText(hAddForm[F_DATE], "2025-01-15");
    setCtlText(hAddForm[F_MONTH], "24");
    setCtlText(hAddForm[F_SHELF], "B-02-1");
    onCommand(g_hMain, IDB_ADD + 40, BN_CLICKED, NULL);
    idNew = g_seqId - 1;
    d = findDrugById(idNew);
    snprintf(note, sizeof(note), "编号=%d 品种=%d→%d", idNew, before, countDrugs());
    total++; pass += uiChk(log, "新增-合法数据入库", d != NULL && countDrugs() == before + 1
                           && d->stock == 60 && d->price > 18.49 && d->price < 18.51, note);
    d = findDrugById(idNew);
    snprintf(note, sizeof(note), "drugs.txt 命中=%d", fileHasText("drugs.txt", "999感冒灵颗粒"));
    total++; pass += uiChk(log, "新增-已写回 drugs.txt", fileHasText("drugs.txt", "999感冒灵颗粒"), note);

    /* ---------- 2. 新增药品：重复名与非法单价应被拦截 ---------- */
    before = countDrugs();
    resetAddForm();
    setCtlText(hAddForm[F_NAME], "感冒灵颗粒");
    setCtlText(hAddCat, "感冒用药");
    setCtlText(hAddForm[F_PRICE], "1.00");
    setCtlText(hAddForm[F_STOCK], "1");
    onCommand(g_hMain, IDB_ADD + 40, BN_CLICKED, NULL);
    getCtlText(GetDlgItem(g_hPage[2], IDB_ADD + 43), buf, sizeof(buf));
    snprintf(note, sizeof(note), "提示=%s 品种=%d", buf, countDrugs());
    total++; pass += uiChk(log, "新增-重名被拦截", countDrugs() == before
                           && strstr(buf, "同名") != NULL, note);

    resetAddForm();
    setCtlText(hAddForm[F_NAME], "测试非法单价");
    setCtlText(hAddCat, "感冒用药");
    setCtlText(hAddForm[F_PRICE], "abc");
    setCtlText(hAddForm[F_STOCK], "1");
    onCommand(g_hMain, IDB_ADD + 40, BN_CLICKED, NULL);
    getCtlText(GetDlgItem(g_hPage[2], IDB_ADD + 43), buf, sizeof(buf));
    snprintf(note, sizeof(note), "提示=%s 品种=%d", buf, countDrugs());
    total++; pass += uiChk(log, "新增-非法单价被拦截", countDrugs() == before
                           && strstr(buf, "单价") != NULL, note);
    resetAddForm();

    /* ---------- 3. 查询：名称模糊与分类过滤 ---------- */
    showPage(3);
    SendMessageW(hQueryMode, CB_SETCURSEL, 0, 0);
    setCtlText(hQueryKey, "感冒");
    onCommand(g_hMain, ID_BTN_QGO, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "名称「感冒」命中=%d 条", ListView_GetItemCount(hQueryLv));
    total++; pass += uiChk(log, "查询-名称模糊命中 3 条", ListView_GetItemCount(hQueryLv) == 3, note);

    SendMessageW(hQueryMode, CB_SETCURSEL, 1, 0);
    setCtlText(hQueryKey, "抗生素");
    onCommand(g_hMain, ID_BTN_QGO, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "分类「抗生素」命中=%d 条", ListView_GetItemCount(hQueryLv));
    total++; pass += uiChk(log, "查询-分类过滤命中 3 条", ListView_GetItemCount(hQueryLv) == 3, note);

    /* ---------- 4. 模拟销售：扣减库存、写流水、出小票 ---------- */
    before = saleCount();
    d = findDrugById(idNew);
    showPage(7);
    setCtlText(hSellKey, "999");
    onCommand(g_hMain, ID_BTN_SFIND, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "候选=%d 条", ListView_GetItemCount(hSellCand));
    total++; pass += uiChk(log, "销售-关键字定位唯一候选", ListView_GetItemCount(hSellCand) == 1, note);
    ListView_SetItemState(hSellCand, 0, LVIS_SELECTED | LVIS_FOCUSED,
                          LVIS_SELECTED | LVIS_FOCUSED);
    if (g_sellSel == NULL) {                /* 列表通知未触发时兜底 */
        g_sellSel = d;
    }
    setCtlText(hSellQty, "10");
    onCommand(g_hMain, ID_BTN_SSELL, BN_CLICKED, NULL);
    d = findDrugById(idNew);
    getCtlText(hSellReceipt, buf, sizeof(buf));
    snprintf(note, sizeof(note), "库存=%d 已售=%d 流水=%d→%d 小票含185.00=%d",
             d->stock, d->sold, before, saleCount(), strstr(buf, "185.00") != NULL);
    total++; pass += uiChk(log, "销售-扣减库存并出票", d->stock == 50 && d->sold == 10
                           && saleCount() == before + 1 && strstr(buf, "185.00") != NULL, note);
    snprintf(note, sizeof(note), "流水命中=%d", fileHasText("sales.txt", "999感冒灵颗粒"));
    total++; pass += uiChk(log, "销售-流水已写回 sales.txt",
                           fileHasText("sales.txt", "999感冒灵颗粒"), note);

    /* ---------- 5. 模拟销售：超量应被拦截 ---------- */
    before = saleCount();
    setCtlText(hSellQty, "999");
    onCommand(g_hMain, ID_BTN_SSELL, BN_CLICKED, NULL);
    d = findDrugById(idNew);
    snprintf(note, sizeof(note), "库存=%d 流水=%d→%d", d->stock, before, saleCount());
    total++; pass += uiChk(log, "销售-超量被拦截", d->stock == 50 && saleCount() == before, note);

    /* ---------- 6. 修改：定位回填并保存 ---------- */
    showPage(4);
    setCtlText(hEditId, "29");
    onCommand(g_hMain, IDB_EDIT + 30, BN_CLICKED, NULL);
    getCtlText(hEditForm[F_NAME], buf, sizeof(buf));
    snprintf(note, sizeof(note), "回填名称=%s 定位=%s", buf, g_editSel != NULL ? "成功" : "失败");
    total++; pass += uiChk(log, "修改-按编号定位并回填", g_editSel != NULL
                           && strcmp(buf, "999感冒灵颗粒") == 0, note);
    setCtlText(hEditForm[F_STOCK], "5");
    onCommand(g_hMain, IDB_EDIT + 32, BN_CLICKED, NULL);
    d = findDrugById(idNew);
    snprintf(note, sizeof(note), "库存=%d", d != NULL ? d->stock : -1);
    total++; pass += uiChk(log, "修改-保存后库存为 5", d != NULL && d->stock == 5, note);

    /* ---------- 7. 库存预警：低于下限应列出 ---------- */
    showPage(6);
    onCommand(g_hMain, ID_BTN_WARNGO, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "预警行数=%d", ListView_GetItemCount(hWarnLv));
    total++; pass += uiChk(log, "预警-库存 5 低于下限 20 被列出",
                           ListView_GetItemCount(hWarnLv) == 1, note);

    /* ---------- 8. 临期阈值：改 90 并写入 config.txt ---------- */
    showPage(5);
    setCtlText(hNearDays, "90");
    onCommand(g_hMain, ID_BTN_NEARGO, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "阈值=%d 临期行数=%d", g_nearDays, ListView_GetItemCount(hNearLv));
    total++; pass += uiChk(log, "临期-阈值改为 90 生效", g_nearDays == 90
                           && ListView_GetItemCount(hNearLv) > 0
                           && fileHasText("config.txt", "nearDays=90"), note);

    /* ---------- 9. 删除：确认后摘链并写回文件 ---------- */
    showPage(4);
    setCtlText(hEditId, "29");
    onCommand(g_hMain, IDB_EDIT + 30, BN_CLICKED, NULL);
    onCommand(g_hMain, IDB_EDIT + 33, BN_CLICKED, NULL);
    snprintf(note, sizeof(note), "品种=%d 目标=%s", countDrugs(),
             findDrugById(idNew) == NULL ? "已移除" : "仍存在");
    total++; pass += uiChk(log, "删除-确认后从档案移除", countDrugs() == 28
                           && findDrugById(idNew) == NULL, note);

    /* ---------- 10. 持久化：重新载入后仍是 28 种 ---------- */
    loadDrugs();
    loadSales();
    refreshAll();
    snprintf(note, sizeof(note), "重载品种=%d 流水=%d", countDrugs(), saleCount());
    total++; pass += uiChk(log, "持久化-重载后删除结果保持", countDrugs() == 28
                           && findDrugById(idNew) == NULL, note);

    /* ---------- 11. 报表导出 ---------- */
    showPage(8);
    onCommand(g_hMain, ID_BTN_REXPORT, BN_CLICKED, NULL);
    {
        char nameAnsi[64];                  /* 报表文件名的 ANSI 形式 */
        FILE *rf;                           /* 报表文件 */
        long size = 0;                      /* 文件字节数 */
        utf8ToAnsi("销售统计报表.txt", nameAnsi, sizeof(nameAnsi));
        buildPath(path, sizeof(path), nameAnsi);
        rf = fopen(path, "rb");
        if (rf != NULL) {
            fseek(rf, 0, SEEK_END);
            size = ftell(rf);
            fclose(rf);
        }
        snprintf(note, sizeof(note), "报表字节=%ld", size);
        total++; pass += uiChk(log, "报表-导出文件非空", size > 200, note);
    }

    /* ---------- 收尾：阈值复原为 180 并保存 ---------- */
    showPage(5);
    setCtlText(hNearDays, "180");
    onCommand(g_hMain, ID_BTN_NEARGO, BN_CLICKED, NULL);
    saveDrugs();
    saveSales();
    saveConfig();

    if (log != NULL) {
        fprintf(log, "\nRESULT: %s (%d/%d)\n", (pass == total) ? "PASS" : "FAIL", pass, total);
        fprintf(log, "SUMMARY kinds=%d stock=%d warn=%d near=%d times=%d amt=%.2f\n",
                countDrugs(), totalStock(), g_statWarn, g_statNear, saleCount(), g_statAmt);
        fclose(log);
    }
    return (pass == total) ? 0 : 1;
}

/* 函数名称：WinMain
 * 功能描述：程序入口：载入数据、注册窗口类、创建主窗口并进入消息循环。
 * 参数说明：标准 WinMain 参数
 * 返回值  ：进程退出码 */
int WINAPI WinMain(HINSTANCE hInst, HINSTANCE hPrev, LPSTR cmdLine, int nShow)
{
    INITCOMMONCONTROLSEX icc;               /* 公共控件初始化结构 */
    WNDCLASSEXW wc;                         /* 窗口类结构 */
    MSG msg;                                /* 消息结构 */
    HWND hwnd;                              /* 主窗口句柄 */
    int shotPage = -1;                      /* 截图模式：目标页面下标，-1 表示正常运行 */
    char shotName[64];                      /* 截图文件名 */
    char shotPath[MAX_PATHBUF];             /* 截图完整路径 */
    int i;                                  /* 循环计数器 */
    (void)hPrev;
    (void)nShow;

    icc.dwSize = sizeof(icc);
    icc.dwICC = ICC_LISTVIEW_CLASSES | ICC_STANDARD_CLASSES;
    InitCommonControlsEx(&icc);

    g_hInst = hInst;
    initDataDir();
    loadConfig();
    loadDrugs();
    loadSales();
    if (g_drugHead == NULL) {
        seedDemoData();
        saveDrugs();
        saveSales();
        saveConfig();
    }

    if (cmdLine != NULL && strstr(cmdLine, "--dump") != NULL) {
        dumpSelfTest();
        return 0;
    }
    shotPath[0] = '\0';
    if (cmdLine != NULL && strstr(cmdLine, "--shot") != NULL) {
        shotPage = atoi(strstr(cmdLine, "--shot") + 6);
        if (shotPage < 0 || shotPage >= PAGE_COUNT) {
            shotPage = 0;
        }
        snprintf(shotName, sizeof(shotName), "gui_shot%d.bmp", shotPage);
        buildPath(shotPath, sizeof(shotPath), shotName);
    }
    if (cmdLine != NULL && strstr(cmdLine, "--uitest") != NULL) {
        g_testMode = 1;                     /* 打开联调模式：抑制弹窗 */
    }

    memset(&wc, 0, sizeof(wc));
    wc.cbSize = sizeof(wc);
    wc.lpfnWndProc = MainProc;
    wc.hInstance = hInst;
    wc.hCursor = LoadCursorW(NULL, IDC_ARROW);
    wc.hbrBackground = (HBRUSH)(COLOR_WINDOW + 1);
    wc.lpszClassName = GUI_CLASS_MAIN;
    wc.hIcon = LoadIconW(NULL, IDI_APPLICATION);
    if (!RegisterClassExW(&wc)) {
        return 1;
    }
    wc.lpfnWndProc = PageProc;
    wc.hbrBackground = NULL;
    wc.lpszClassName = GUI_CLASS_PAGE;
    if (!RegisterClassExW(&wc)) {
        return 1;
    }

    hwnd = CreateWindowExW(0, GUI_CLASS_MAIN, GUI_TITLE,
                           WS_OVERLAPPED | WS_CAPTION | WS_SYSMENU | WS_MINIMIZEBOX,
                           CW_USEDEFAULT, CW_USEDEFAULT, WIN_W + 16, WIN_H + 39,
                           NULL, NULL, hInst, NULL);
    if (hwnd == NULL) {
        return 1;
    }
    g_hMain = hwnd;
    ShowWindow(hwnd, SW_SHOW);
    UpdateWindow(hwnd);

    if (g_testMode) {                       /* 联调模式：驱动一轮业务后退出 */
        int rc = uiSelfTest();
        DestroyWindow(hwnd);
        return rc;
    }

    if (shotPage >= 0) {
        showPage(shotPage);
        SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0,
                     SWP_NOMOVE | SWP_NOSIZE | SWP_SHOWWINDOW);
        SetForegroundWindow(hwnd);
        BringWindowToTop(hwnd);
        for (i = 0; i < 40; i++) {
            while (PeekMessageW(&msg, NULL, 0, 0, PM_REMOVE)) {
                TranslateMessage(&msg);
                DispatchMessageW(&msg);
            }
            Sleep(20);
        }
        saveWindowBmp(hwnd, shotPath);
        SetWindowPos(hwnd, HWND_NOTOPMOST, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE);
        {
            FILE *log = fopen("gui_shot.log", "a");
            if (log != NULL) {
                fprintf(log, "page=%d arch=%d near=%d warn=%d cand=%d rep=%d\n",
                        shotPage,
                        hArchLv ? ListView_GetItemCount(hArchLv) : -1,
                        hNearLv ? ListView_GetItemCount(hNearLv) : -1,
                        hWarnLv ? ListView_GetItemCount(hWarnLv) : -1,
                        hSellCand ? ListView_GetItemCount(hSellCand) : -1,
                        hRepLv ? ListView_GetItemCount(hRepLv) : -1);
                fclose(log);
            }
        }
        DestroyWindow(hwnd);
        return 0;
    }

    while (GetMessageW(&msg, NULL, 0, 0) > 0) {
        TranslateMessage(&msg);
        DispatchMessageW(&msg);
    }
    return (int)msg.wParam;
}
